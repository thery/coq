(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

module SubtermPath = struct
  (* the indices of the path, reversed: the last one first, so that a path
     shares its tail with the path of its parent *)
  type t = int list
  let root = []
  let child p i = i :: p
  let rec ancestor p k =
    if k <= 0 then Some p else match p with [] -> None | _ :: p -> ancestor p (k - 1)
  let to_list p = List.rev p
end

let child_path p i = Option.map (fun p -> SubtermPath.child p i) p
let ancestor_path p k = Option.bind p (fun p -> SubtermPath.ancestor p k)

type 'a t = {
  v   : 'a;
  loc : Loc.t option;
  path : SubtermPath.t option;
}

let make ?loc ?path v = { v; loc; path }

let with_path path n = { n with path }

let map f n = { n with v = f n.v }
let map_with_loc f n = { n with v = f ?loc:n.loc n.v }
let map_from_loc f l =
  let loc, v = l in
  { v = f ?loc v ; loc; path = None }

let with_val f n = f n.v
let with_loc_val f n = f ?loc:n.loc n.v

let eq f x y = f x.v y.v

module Smart = struct
  let map f n =
    let v' = f n.v in
    if v' == n.v then n
    else {n with v=v'}
end
