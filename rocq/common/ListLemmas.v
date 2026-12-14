From Stdlib Require Import List.

(* Forall *)
Lemma Forall_map_l : forall (A : Type) (P P' : A -> Prop) f xs,
  Forall P xs ->
  (forall x, P x -> P' (f x)) ->
  Forall P' (map f xs).
Proof.
  intros A P P' f xs H Hf.
  induction H; simpl.
  - constructor.
  - constructor.
    + apply Hf. assumption.
    + assumption.
Qed.

Lemma Forall_nth_error : forall (A : Type) (P : A -> Prop) xs i x,
  Forall P xs ->
  nth_error xs i = Some x ->
  P x.
Proof.
  intros A P xs i x H Hi.
  rewrite Forall_forall in H. apply H.
  eapply nth_error_In. eassumption.
Qed.

(* Forall2 *)
Lemma Forall2_map_l : forall (A B : Type) (R R' : A -> B -> Prop) f xs ys,
  Forall2 R xs ys ->
  (forall x y, R x y -> R' (f x) y) ->
  Forall2 R' (map f xs) ys.
Proof.
  intros A B R R' f xs ys H Hf.
  induction H; simpl.
  - constructor.
  - constructor.
    + apply Hf. assumption.
    + assumption.
Qed.

Lemma Forall2_map_lr : forall (A B : Type) (R R' : A -> B -> Prop) f g xs ys,
  Forall2 R xs ys ->
  (forall x y, R x y -> R' (f x) (g y)) ->
  Forall2 R' (map f xs) (map g ys).
Proof.
  intros A B R R' f g xs ys H Hfg.
  induction H; simpl.
  - constructor.
  - constructor.
    + apply Hfg. assumption.
    + assumption.
Qed.

Lemma Forall2_nth_error_l : forall (A B : Type) (R : A -> B -> Prop) xs ys i x,
  Forall2 R xs ys ->
  nth_error xs i = Some x ->
  exists y, nth_error ys i = Some y /\ R x y.
Proof.
  intros A B R xs ys i x H.
  revert i.
  induction H; intros i Hi.
  - destruct i; discriminate.
  - destruct i; simpl in *.
    + inversion Hi; subst. exists y. split.
      * reflexivity.
      * assumption.
    + apply IHForall2. assumption.
Qed.

Lemma Forall2_nth_error_r : forall (A B : Type) (R : A -> B -> Prop) xs ys i y,
  Forall2 R xs ys ->
  nth_error ys i = Some y ->
  exists x, nth_error xs i = Some x /\ R x y.
Proof.
  intros A B R xs ys i y H.
  revert i.
  induction H; intros i Hi.
  - destruct i; discriminate.
  - destruct i; simpl in *.
    + inversion Hi; subst. exists x. split.
      * reflexivity.
      * assumption.
    + apply IHForall2. assumption.
Qed.

Lemma Forall2_replace : forall (A B : Type) (R R' : A -> B -> Prop) vs t t' ts Ts,
  Forall2 R (vs ++ t :: ts) Ts ->
  (forall x y, R x y -> R' x y) ->
  (forall y, R t y -> R' t' y) ->
  Forall2 R' (vs ++ t' :: ts) Ts.
Proof.
  intros A B R R' vs t t' ts Ts H HR Ht.
  apply Forall2_app_inv_l in H.
  destruct H as [Ts1 [Ts2 [H1 [H2 HTs] ] ] ].
  subst Ts. inversion H2; subst.
  apply Forall2_app.
  - eapply Forall2_impl; eassumption.
  - constructor.
    + apply Ht. assumption.
    + eapply Forall2_impl; eassumption.
Qed.

Lemma nth_error_replace : forall (A : Type) (vs : list A) t t' ts i x,
  nth_error (vs ++ t' :: ts) i = Some x ->
  nth_error (vs ++ t :: ts) i = Some x \/
  (nth_error (vs ++ t :: ts) i = Some t /\ x = t').
Proof.
  intros A vs t t' ts i x H.
  generalize dependent i. induction vs as [|v vs IH]; intros i H.
  - destruct i as [|i]; simpl in *.
    + right. inversion H. split; reflexivity.
    + left. assumption.
  - destruct i as [|i]; simpl in *.
    + left. assumption.
    + apply IH. assumption.
Qed.

Lemma Forall2_Forall_l : forall (A B : Type) (R : A -> B -> Prop) (P : A -> Prop) xs ys,
  Forall2 R xs ys ->
  (forall x y, R x y -> P x) ->
  Forall P xs.
Proof.
  intros A B R P xs ys H HP.
  induction H.
  - constructor.
  - constructor.
    + eapply HP. eassumption.
    + assumption.
Qed.

Lemma Forall2_Forall_r : forall (A B : Type) (R : A -> B -> Prop) (P : B -> Prop) xs ys,
  Forall2 R xs ys ->
  (forall x y, R x y -> P y) ->
  Forall P ys.
Proof.
  intros A B R P xs ys H HP.
  induction H.
  - constructor.
  - constructor.
    + eapply HP. eassumption.
    + assumption.
Qed.

Lemma Forall2_Forall_r_and : forall (A B : Type) (R : A -> B -> Prop) (P : B -> Prop) xs ys,
  Forall2 R xs ys ->
  Forall P ys ->
  Forall2 (fun x y => R x y /\ P y) xs ys.
Proof.
  intros A B R P xs ys H HP.
  induction H.
  - constructor.
  - inversion HP; subst. constructor.
    + split; assumption.
    + apply IHForall2. assumption.
Qed.

Lemma Forall_Forall2_diag : forall (A : Type) (R : A -> A -> Prop) xs,
  Forall (fun x => R x x) xs ->
  Forall2 R xs xs.
Proof.
  intros A R xs H.
  induction H.
  - constructor.
  - constructor; assumption.
Qed.

Lemma Forall2_refl : forall (A : Type) (R : A -> A -> Prop) xs,
  (forall x, R x x) ->
  Forall2 R xs xs.
Proof.
  intros A R xs HR.
  induction xs.
  - constructor.
  - constructor.
    + apply HR.
    + assumption.
Qed.

Lemma Forall2_flip : forall (A B : Type) (R : A -> B -> Prop) (R' : B -> A -> Prop) xs ys,
  Forall2 R xs ys ->
  (forall x y, R x y -> R' y x) ->
  Forall2 R' ys xs.
Proof.
  intros A B R R' xs ys H HR.
  induction H.
  - constructor.
  - constructor.
    + apply HR. assumption.
    + assumption.
Qed.

Lemma Forall2_trans : forall (A B C : Type)
  (R1 : A -> B -> Prop) (R2 : B -> C -> Prop) (R3 : A -> C -> Prop) xs ys zs,
  Forall2 R1 xs ys ->
  Forall2 R2 ys zs ->
  (forall x y z, R1 x y -> R2 y z -> R3 x z) ->
  Forall2 R3 xs zs.
Proof.
  intros A B C R1 R2 R3 xs ys zs H1.
  generalize dependent zs.
  induction H1; intros zs H2 HR.
  - inversion H2. constructor.
  - inversion H2; subst. constructor.
    + eapply HR; eassumption.
    + apply IHForall2; assumption.
Qed.

Lemma Forall2_confluence : forall (A : Type) (R1 R2 R3 R4 : A -> A -> Prop) xs ys zs,
  Forall2 R1 xs ys ->
  Forall2 R2 xs zs ->
  (forall x y z, R1 x y -> R2 x z -> exists w, R3 y w /\ R4 z w) ->
  exists ws, Forall2 R3 ys ws /\ Forall2 R4 zs ws.
Proof.
  intros A R1 R2 R3 R4 xs ys zs H1.
  generalize dependent zs.
  induction H1; intros zs H2 HR.
  - inversion H2. exists nil. split; constructor.
  - inversion H2; subst.
    destruct (HR x y y0 H H4) as [w [Hw1 Hw2] ].
    destruct (IHForall2 l'0 H6 HR) as [ws [Hws1 Hws2] ].
    exists (w :: ws). split; constructor; assumption.
Qed.
