"""Rebuild the certificate deterministically and test a one-rule mutation."""
from pathlib import Path
import sys
from branch import attempt, to_lean

G = {
    ("X","a"): [("X","X")], ("X","b"): [()],
    ("Y","a"): [("Z",),("T",)], ("Y","b"): [()],
    ("Z","b"): [("Y",)], ("T","a"): [("Y","Y","Y")],
}
inputs = ("ab","XYZT",("X",),("Y",))

def main():
    assert attempt(G,*inputs,1,1,8) == ("unknown",None)
    answer,c = attempt(G,*inputs,2,1,8)
    assert answer == "equal"
    print("Branching example", answer, "dimensions", c.ranks, "used rows", len(c.rows))
    mutated = {**G, ("T","a"): [("Y","Y")]}
    verdict,w = attempt(mutated,*inputs,2,1,8)
    assert verdict == "different" and "".join(w) == "aabb"
    print("Mutant", verdict, "on", "".join(w))
    proof = to_lean(G,*inputs,c,"Trees",prediction=True)
    proof += """
namespace Trees
def mutant : Grammar Node Letter := fun i a =>
  if i == 3 && a == 0 then [[1,1]] else G i a
theorem mutant_inequivalent : ¬ (∀ w, Language mutant source w ↔ Language mutant target w) :=
  different mutant source target [0,0,1,1] (by decide)
#print axioms mutant_inequivalent
end Trees
"""
    path = Path(__file__).resolve().parents[1] / "lean" / "Trees.lean"
    if "--write" in sys.argv:
        path.write_text(proof,encoding="utf-8")
    else:
        assert path.read_text(encoding="utf-8") == proof, "Certificate mismatch"

if __name__ == "__main__":
    main()
