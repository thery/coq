(************************************************************************)
(*         *      The Rocq Prover / The Rocq Development Team           *)
(*  v      *         Copyright INRIA, CNRS and contributors             *)
(* <O___,, * (see version control and CREDITS file for authors & dates) *)
(*   \VV/  **************************************************************)
(*    //   *    This file is distributed under the terms of the         *)
(*         *     GNU Lesser General Public License Version 2.1          *)
(*         *     (see LICENSE file for the text of the license)         *)
(************************************************************************)

(** Paths of subterms (Printing Subterm Paths, see the reference manual).
    A path is the list of the indices of the immediate subterms that lead
    from the root of the printed term to a subterm. A path shares its
    representation with the path of its parent, so that the paths of all
    the nodes of a term take memory linear in the size of the term. *)
module SubtermPath : sig
  type t

  (** the path of the root *)
  val root : t

  (** [child p i] is the path of the immediate subterm [i] of the subterm
      at [p], in constant time and memory *)
  val child : t -> int -> t

  (** [ancestor p k] is the path of the subterm [k] levels above the one at
      [p], if there is one, in time [O(k)] *)
  val ancestor : t -> int -> t option

  (** [to_list p] is the list of the indices of [p], root first, in time
      and memory linear in its length *)
  val to_list : t -> int list
end

(** [child_path p i] and [ancestor_path p k] are [SubtermPath.child] and
    [SubtermPath.ancestor] on the path of a node, which has one only when
    paths are asked for *)
val child_path : SubtermPath.t option -> int -> SubtermPath.t option
val ancestor_path : SubtermPath.t option -> int -> SubtermPath.t option

(** ['a CAst.t] wraps a value of type ['a] with (optional) source location information.
    It is notably used to add location information to AST nodes. *)
type 'a t = private {
  v   : 'a;
  loc : Loc.t option;
  path : SubtermPath.t option;
  (** The path of the subterm of the term being printed this node comes
      from (see Printing Subterm Paths in the reference manual), when
      such paths are asked for ([None] otherwise). It is set by
      detyping and kept by externalisation, so that the printer can tag the
      printed node with it. *)
}

val make : ?loc:Loc.t -> ?path:SubtermPath.t -> 'a -> 'a t

(** [with_path p n] is [n] with the path [p] *)
val with_path : SubtermPath.t option -> 'a t -> 'a t

val map : ('a -> 'b) -> 'a t -> 'b t
val map_with_loc : (?loc:Loc.t -> 'a -> 'b) -> 'a t -> 'b t
val map_from_loc : (?loc:Loc.t -> 'a -> 'b) -> 'a Loc.located -> 'b t

val with_val : ('a -> 'b) -> 'a t -> 'b
val with_loc_val : (?loc:Loc.t -> 'a -> 'b) -> 'a t -> 'b

val eq : ('a -> 'a -> bool) -> 'a t -> 'a t -> bool

module Smart : sig
  val map : ('a -> 'a) -> 'a t -> 'a t
end
