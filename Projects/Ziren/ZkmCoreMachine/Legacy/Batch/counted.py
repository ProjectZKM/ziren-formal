"""Replace two steps that Picus emits for SyscallInstrs without the hypothesis they need.

In the case `x70 = 1`, a row that the commit chain counts, Picus derives that the flag `x71` of the range
check of the second argument is zero: the row is a commit (`c106`), so the last byte `x19` of the argument is
zero (`c99`) and not 127. The two lemmas it writes for this step leave out `c106`, and without it they are
false: on a row that neither halts nor calls a table nothing fixes whether the check is on. This module proves
the step from the four constraints that it uses. The statement and the relation of the chip stay as extracted,
which `current_inputs.correspondence` compares.
"""
import re

LEMMAS = """theorem counted_flag {x19 x48 x50 x71 : F} (c99 : cj99 x19 x48 x50) (c106 : cj106 x48 x50 (1 : F))
    (c33 : cj33 x19 x71) : x71 = (0 : F) := by
  dsimp only [cj99, cj106, cj33] at c99 c106 c33
  have commit : x48 + x50 = 1 := by linear_combination c106
  have byte : x19 = 0 := by rw [commit, one_mul] at c99; exact c99
  rw [byte, zero_sub] at c33
  exact (mul_eq_zero.mp c33).resolve_right (neg_ne_zero.mpr (by decide))

theorem counted_flags {x19 x48 x50 x71 y71 : F} (c99 : cj99 x19 x48 x50)
    (c106 : cj106 x48 x50 (1 : F)) (c33 : cj33 x19 x71) (d33 : cj33 x19 y71) : y71 = x71 :=
  (counted_flag c99 c106 d33).trans (counted_flag c99 c106 c33).symm
"""
STEPS = [("st668", r"y71 = x71", "counted_flags c99 c106 c33 d33"),
         ("st669", r"x71 = (0 : F)", "counted_flag c99 c106 c33")]


def once(pattern, replacement, text):
    text, count = re.subn(pattern, lambda _: replacement, text, flags=re.M)
    if count != 1:
        raise ValueError(f"Review the SyscallInstrs steps, {count} matches of {pattern[:60]}")
    return text


def prove(body):
    """Use the proofs above at the only place where the two lemmas occur."""
    for i, (lemma, goal, proof) in enumerate(STEPS):
        # The lemma ends with its one-line proof, and its only use is one line of the derivation.
        body = once(rf"^theorem {lemma} \{{[^\n]*\n[^\n]*\n    {re.escape(goal)} := by\n  [^\n]*\n",
                    LEMMAS if i == 0 else "", body)
        body = once(rf"{re.escape(goal)} := by first \| exact {lemma} [^\n]*$", f"{goal} := {proof}", body)
        if re.search(rf"\b{lemma}\b", body):
            raise ValueError(f"Review the SyscallInstrs steps, {lemma} is used elsewhere")
    return body
