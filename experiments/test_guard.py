"""Regenerate two Lean proofs in memory and check guarded search failures."""
from pathlib import Path
import sys
from guard import attempt, check_proof, instance, to_lean
from test_branch import G, inputs

forest = {
    ("T", "a"): [("T", "T")], ("T", "b"): [()],
    ("X", "a"): [("T", "T"), ("T", "T", "X")],
    ("X", "b"): [(), ("X",)],
}
forest_args = ("ba", "XT", ("X", "T"), ("T", "X"))


def main():
    result, proof = attempt(forest, *forest_args)
    assert result == "equal" and proof.calls == [[((), 0, (0,))]]
    print("Forest right-guarded proof", len(proof.rows), "row,", len(proof.facts[0]), "facts")
    assert attempt(forest, *forest_args, call_radius=0)[0] == "unknown"
    text1 = to_lean(forest, *forest_args, proof, "GeneratedForest")
    eqs, goal, _ = instance(forest, *forest_args)
    proof.calls[0] = [((), 0, ())]
    proof.facts[0] = []
    try:
        check_proof(eqs, goal, proof)
    except ValueError as ex:
        assert "Unguarded" in str(ex)
    else:
        raise AssertionError("Unsound circular proof accepted")
    assert attempt(G, *inputs, call_radius=1)[0] == "unknown"
    result, proof = attempt(G, *inputs, call_radius=2)
    assert result == "equal" and len(proof.rows) > 1
    print("Guarded tree proof", proof.dimensions, "used rows", len(proof.rows))
    text2 = to_lean(G, *inputs, proof, "GeneratedTrees")
    mutant = {**G, ("T", "a"): [("Y", "Y")]}
    assert attempt(mutant, *inputs, call_radius=2) == ("different", tuple("aabb"))
    output = text1 + "\n" + text2.removeprefix("import Guard\n")
    path = Path(__file__).resolve().parents[1] / "lean" / "GuardDemo.lean"
    if "--write" in sys.argv:
        path.write_text(output, encoding="utf-8")
    else:
        assert output == path.read_text(encoding="utf-8"), "Generated Lean proof differs"


if __name__ == "__main__":
    main()
