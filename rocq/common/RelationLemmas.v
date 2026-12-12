From Stdlib Require Import Relations.

(* reflexive transitive closure *)
Lemma rt1n_append :
  forall X R (S T U: X), (clos_refl_trans_1n X R S T) /\ (R T U) -> (clos_refl_trans_1n X R S U).
Proof.
  intros. destruct H. generalize dependent U.
  induction H; intros.
  - econstructor.
    + eassumption.
    + apply rt1n_refl.
  - econstructor.
    + eassumption.
    + apply IHclos_refl_trans_1n. assumption.
Qed.
