import K49b_R0
import K49b_R1
import K49b_R2
import K49b_R3
import K49b_R4
import K49b_R5
import K49b_R6
import K49b_R7
import K49b_S0
import K49b_T0
import K49b_S1
import K49b_T1
import K49b_S2
import K49b_T2
import K49b_S3
import K49b_T3
import K49b_Closed0
import K49b_Closed1
/-!
111100 tickets of 6 numbers from 49 guarantee 5 correct numbers in every draw of 6.
Checked by Lean's kernel alone: no `native_decide`, so the compiler is not trusted.
How it works: the design is mapped to itself by two permutations P0 and P1 of the 49 numbers. Their products move
every set of three numbers to one of 35 base triples, and all draws containing a base triple are checked one by one.
-/
set_option maxRecDepth 100000
set_option maxHeartbeats 0
namespace K49b
open Sym
theorem triples : ∀ a, a < 49 → ∃ row, rowTest Q0 Q1 reps row a = true
  | 0, _ => w0
  | 1, _ => w1
  | 2, _ => w2
  | 3, _ => w3
  | 4, _ => w4
  | 5, _ => w5
  | 6, _ => w6
  | 7, _ => w7
  | 8, _ => w8
  | 9, _ => w9
  | 10, _ => w10
  | 11, _ => w11
  | 12, _ => w12
  | 13, _ => w13
  | 14, _ => w14
  | 15, _ => w15
  | 16, _ => w16
  | 17, _ => w17
  | 18, _ => w18
  | 19, _ => w19
  | 20, _ => w20
  | 21, _ => w21
  | 22, _ => w22
  | 23, _ => w23
  | 24, _ => w24
  | 25, _ => w25
  | 26, _ => w26
  | 27, _ => w27
  | 28, _ => w28
  | 29, _ => w29
  | 30, _ => w30
  | 31, _ => w31
  | 32, _ => w32
  | 33, _ => w33
  | 34, _ => w34
  | 35, _ => w35
  | 36, _ => w36
  | 37, _ => w37
  | 38, _ => w38
  | 39, _ => w39
  | 40, _ => w40
  | 41, _ => w41
  | 42, _ => w42
  | 43, _ => w43
  | 44, _ => w44
  | 45, _ => w45
  | 46, _ => w46
  | 47, _ => w47
  | 48, _ => w48
  | n+49, h => absurd h (by omega)
theorem reps_ok : ∀ S ∈ reps, CovSup design S := by
  intro S hS
  simp only [reps, List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact r0
  · exact r1
  · exact r2
  · exact r3
  · exact r4
  · exact r5
  · exact r6
  · exact r7
  · exact r8
  · exact r9
  · exact r10
  · exact r11
  · exact r12
  · exact r13
  · exact r14
  · exact r15
  · exact r16
  · exact r17
  · exact r18
  · exact r19
  · exact r20
  · exact r21
  · exact r22
  · exact r23
  · exact r24
  · exact r25
  · exact r26
  · exact r27
  · exact r28
  · exact r29
  · exact r30
  · exact r31
  · exact r32
  · exact r33
  · exact r34

/-- there are 111100 tickets -/
theorem size : design.length = 111100 := (leaves_eq tree).trans (by decide +kernel)
/-- every ticket is a set of 6 of the 49 numbers -/
theorem tickets_ok : ∀ B ∈ design, B < 2^49 ∧ hits B (List.range 49) = 6 := by
  have h : allT sixOf49 tree = true := (allT_node (allT_node (allT_node (allT_node (allT_node s2 s5) (allT_node s8 s11)) (allT_node (allT_node s14 s17) (allT_node s20 s23))) (allT_node (allT_node (allT_node s26 s29) (allT_node s32 s35)) (allT_node (allT_node s38 s41) (allT_node s44 s47)))) (allT_node (allT_node (allT_node (allT_node s50 s53) (allT_node s56 s59)) (allT_node (allT_node s62 s65) (allT_node s68 s71))) (allT_node (allT_node (allT_node s74 s77) (allT_node s80 s83)) (allT_node (allT_node s86 s89) (allT_node s92 s95)))))
  exact fun B hB => sixOf49_spec (allT_spec _ tree h B hB)
/-- every draw of 6 numbers (in increasing order) shares at least 5 numbers with some ticket -/
theorem covers : ∀ D : List Nat, D.length = 6 → D.Pairwise (· < ·) → (∀ x ∈ D, x < 49) →
    ∃ B ∈ design, 5 ≤ hits B D :=
  all_draws closed0 closed1 inv0 inv1 reps triples reps_ok
end K49b
#print axioms K49b.size
#print axioms K49b.tickets_ok
#print axioms K49b.covers
