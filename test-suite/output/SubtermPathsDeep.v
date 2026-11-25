(* Set Printing Subterm Paths on a deep term: a list of 300 numbers, whose
   nodes are at depth up to 300 (and whose numbers are unary, so that the
   term has about 45000 nodes). The document carries each path as the step
   from the enclosing tagged box; the terminal decodes these steps and
   shows the full paths, so this output is that of the full paths (the
   element i is at the path 3.3...3.2, with i times 3). Printing it takes
   memory linear in the size of the term. *)

Fixpoint seq (s n : nat) : list nat :=
  match n with 0 => nil | S n => cons s (seq (S s) n) end.

Definition l := Eval compute in seq 0 300.

Set Printing Depth 1000000.
Set Printing Subterm Paths.
Print l.
Unset Printing Subterm Paths.
