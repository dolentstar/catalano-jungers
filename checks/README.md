# Computational checks

Run the scripts from the repository root with Python 3.10 or later on Linux or macOS. They use only the standard library. The searches are deterministic. The first four searches have a 27-second wall-clock guard.

| Command | Scope | Method |
|---|---|---|
| `python3 checks/check.py` | 678 ordered pairs | Forward breadth-first search from the full state set |
| `python3 checks/inverse.py` | 2,610 ordered pairs | Reverse breadth-first search from all singletons using full preimages |
| `python3 checks/maxima.py` | 726 ordered pairs | Compare *all* maximizers with both the arc condition and the explicit arrow list |
| `python3 checks/subsets.py` | 505,276 subset instances | Compare distances in the full subset graph with interval-cover costs and Cardoso's bound |
| `python3 checks/words.py` | 908 ordered pairs | Count shortest words by forward BFS, preserving letter multiplicities |
| `python3 checks/covers.py` | 81,888 subset instances | Compare interval costs with reverse distances using independently constructed transitions |

The scopes overlap. The first two searches cover the orders in Conjecture 16 through 13 and 20 respectively, excluding 6. The third covers every order from 3 to 13. The fourth covers all nonempty subsets of synchronizing path automata from 3 to 12 states.

For example, the maximizing arrows at order eight are 1→6, 2→5, 3→4, 6→5, 7→4 and 8→3. All six have threshold 31.

The first four scripts share the transition tables in `check.py`. The last two construct their own transitions for orders 3 through 14 and 3 through 10 respectively. The two search directions use different representations and neither prunes by the interval theorem. The Lean proof is independent of these computations.

The separate `audit.py` script reads the output of `Audit.lean` and rejects extra axioms or missing reports.
