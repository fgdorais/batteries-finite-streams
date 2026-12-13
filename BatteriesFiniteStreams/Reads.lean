/-
Copyright (c) 2026 François G. Dorais. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: François G. Dorais
-/
module

public import BatteriesFiniteStreams.Finite
public import Batteries.Data.Stream

/-! # Reading from Streams

`Std.Stream.Reads s xs t` holds when reading the values `xs` from the stream `s` leaves the
stream `t`. This module provides basic lemmas about `Reads`, and specializations to lists and to
positions in string slices.
-/

namespace Std.Stream

/-- `Reads s xs t` holds when reading the values `xs` from the stream `s` leaves the stream `t`. -/
public inductive Reads [Stream σ α] : σ → List α → σ → Prop
  /-- Reading nothing leaves the stream unchanged. -/
  | nil (s : σ) : Reads s [] s
  /-- Read one value, then the rest. -/
  | cons : next? s = some (x, s') → Reads s' xs t → Reads s (x :: xs) t

public theorem Reads.append [Stream σ α] {s t u : σ} (h₁ : Reads s xs t) (h₂ : Reads t ys u) :
    Reads s (xs ++ ys) u := by
  induction h₁ with
  | nil => exact h₂
  | cons h _ ih => exact .cons h (ih h₂)

public theorem Reads.drop [Stream σ α] {s t : σ} (h : Reads s xs t) (n : Nat) :
    Stream.drop s (xs.length + n) = Stream.drop t n := by
  induction h with
  | nil => simp
  | @cons s x s' xs t h₁ _ ih =>
    rw [List.length_cons, Nat.add_right_comm, Stream.drop, h₁]
    exact ih

public theorem Reads.eq_drop [Stream σ α] {s t : σ} (h : Reads s xs t) :
    t = Stream.drop s xs.length := by
  have := h.drop 0; rw [Nat.add_zero] at this; exact this.symm

public theorem Reads.split [Stream σ α] {s t : σ} {xs ys : List α} (h : Reads s (xs ++ ys) t) :
    Reads s xs (Stream.drop s xs.length) ∧ Reads (Stream.drop s xs.length) ys t := by
  induction xs generalizing s with
  | nil => exact ⟨.nil _, h⟩
  | cons x xs ih =>
    cases h with
    | @cons _ _ s' _ _ h₁ h₂ =>
      obtain ⟨ih₁, ih₂⟩ := ih h₂
      have hd : Stream.drop s (x :: xs).length = Stream.drop s' xs.length := by
        rw [List.length_cons, Stream.drop, h₁]
      rw [hd]
      exact ⟨.cons h₁ ih₁, ih₂⟩

public theorem Reads.list {l t : List α} (h : Reads l xs t) : l = xs ++ t := by
  induction h with
  | nil => rfl
  | @cons l x l' xs t h₁ _ ih =>
    match l, h₁ with
    | _ :: _, h₁ =>
      simp only [Stream.next?, Option.some.injEq, Prod.mk.injEq] at h₁
      obtain ⟨rfl, rfl⟩ := h₁
      rw [ih, List.cons_append]

public theorem Reads.toList [HasNextRelation σ α] {s t : σ} (h : Reads s xs t) :
    ∀ [Stream.Finite s] [Stream.Finite t], Finite.toList s = xs ++ Finite.toList t := by
  induction h with
  | nil => intros; rfl
  | @cons s x s' xs t h₁ _ ih =>
    intros
    have : Stream.Finite s' := .ofSome h₁
    rw [Finite.toList_some h₁, ih, List.cons_append]

public theorem Finite.foldl_eq_foldl_toList [HasNextRelation σ α] (s : σ) [Stream.Finite s]
    (f : β → α → β) (init : β) : Finite.foldl s f init = (Finite.toList s).foldl f init := by
  match h : next? s with
  | none => rw [Finite.foldl_none h, Finite.toList_none h]; rfl
  | some (x, t) =>
    have : Stream.Finite t := .ofSome h
    rw [Finite.foldl_some h, Finite.toList_some h, List.foldl_cons,
      foldl_eq_foldl_toList t]
termination_by Finite.wrap s

end Std.Stream

namespace String.Slice
open Std.Stream

public theorem next?_pos_eq_none {s : Slice} {p : s.Pos} :
    Std.Stream.next? p = none ↔ p = s.endPos := by
  simp only [Std.Stream.next?]; split <;> simp_all

public theorem next?_pos_eq_some {s : Slice} {p q : s.Pos} :
    Std.Stream.next? p = some (x, q) ↔ ∃ h : p ≠ s.endPos, p.get h = x ∧ p.next h = q := by
  simp only [Std.Stream.next?]; split <;> simp_all

public theorem Pos.reads_offset {s : Slice} {p q : s.Pos} (h : Reads p xs q) :
    q.offset.byteIdx = p.offset.byteIdx + (xs.map Char.utf8Size).sum := by
  induction h with
  | nil => simp
  | @cons p x p' xs q h₁ _ ih =>
    obtain ⟨hp, rfl, rfl⟩ := next?_pos_eq_some.1 h₁
    rw [ih, Pos.byteIdx_offset_next]
    simp [Nat.add_assoc]

public theorem Pos.le_of_reads {s : Slice} {p q : s.Pos} (h : Reads p xs q) : p ≤ q := by
  rw [Slice.Pos.le_iff, Pos.Raw.le_iff, reads_offset h]
  exact Nat.le_add_right ..

public theorem Pos.reads_toList {s : Slice} (p : s.Pos) :
    Reads p (Finite.toList p) s.endPos := by
  match h : Std.Stream.next? p with
  | none =>
    rw [Finite.toList_none h, next?_pos_eq_none.1 h]
    exact .nil _
  | some (x, q) =>
    rw [Finite.toList_some h]
    exact .cons h (reads_toList q)
termination_by Finite.wrap p

public theorem utf8ByteSize_eq_sum (s : Slice) :
    s.utf8ByteSize = ((Finite.toList s.startPos).map Char.utf8Size).sum := by
  have := Pos.reads_offset (Pos.reads_toList s.startPos)
  rwa [offset_endPos, byteIdx_rawEndPos, offset_startPos, Pos.Raw.byteIdx_zero,
    Nat.zero_add] at this

public theorem utf8ByteSize_eq_zero_iff (s : Slice) :
    s.utf8ByteSize = 0 ↔ Finite.toList s.startPos = [] := by
  rw [utf8ByteSize_eq_sum]
  constructor
  · intro h
    cases hl : Finite.toList s.startPos with
    | nil => rfl
    | cons c l =>
      rw [hl] at h
      have := Char.utf8Size_pos c
      simp at h; lia
  · intro h; simp [h]

public theorem le_drop {s : Slice} (p : s.Pos) (n : Nat) : p ≤ Std.Stream.drop p n := by
  induction n generalizing p with
  | zero => exact Slice.Pos.le_refl _
  | succ n ih =>
    rw [Std.Stream.drop]
    split
    · exact Slice.Pos.le_refl _
    · next q h => exact Slice.Pos.le_trans (Pos.le_of_reads (.cons h (.nil _))) (ih q)

public theorem drop_le_drop {s : Slice} (p : s.Pos) (h : m ≤ n) :
    Std.Stream.drop p m ≤ Std.Stream.drop p n := by
  induction m generalizing p n with
  | zero => exact le_drop ..
  | succ m ih =>
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
    rw [Std.Stream.drop, Std.Stream.drop]
    split
    · exact Slice.Pos.le_refl _
    · exact ih _ (by lia)

end String.Slice
