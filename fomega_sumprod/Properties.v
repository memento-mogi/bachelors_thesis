From Stdlib Require Import List.
From FomegaSumProd Require Export Definitions.

Ltac dauto := try (intros _x; destruct _x; auto).

(* Forall / Forall2 helpers *)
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

Lemma Forall2_Forall_l : forall (A B : Type) (R : A -> B -> Prop) (P : A -> Prop) xs ys,
  Forall2 R xs ys ->
  (forall x y, R x y -> P x) ->
  Forall P xs.
Proof.
  intros A B R P xs ys H HP.
  induction H.
  - constructor.
  - constructor.
    + apply HP with (y := y). assumption.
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
    + apply HP with (x := x). assumption.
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
    + apply HR with y; assumption.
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

(* Properties *)
(* Basic lemmas on type evaluation and equivalence *)
Lemma multi_append : 
  forall X R (S T U: X), (multi R S T) /\ (R T U) -> (multi R S U).
Proof.
  intros. destruct H. generalize dependent U.
  induction H; intros.
  - apply multi_step with U.
    + assumption.
    + apply multi_refl.
  - apply multi_step with T2.
    + assumption.
    + apply IHmulti. assumption.
Qed.

Definition tyeval_append := multi_append Ty type_eval_step.
Definition tyeq_append := multi_append Ty type_eval_step_lr.

Lemma tyeval_refl :
  forall T, T ==> T.
  induction T using Ty_ind2; constructor; try assumption.
  - apply Forall_Forall2_diag. assumption.
  - apply Forall_Forall2_diag. assumption.
Qed.

Lemma tyeq_sym :
  forall S T, S === T -> T === S.
Proof.
  intros. induction H.
  - apply multi_refl.
  - apply tyeq_append with T2. split.
    + assumption.
    + destruct H; [right | left]; assumption.
Qed.

Lemma tyeq_trans :
  forall S T U, (S === U) /\ (U === T) -> S === T.
Proof.
  intros. destruct H as [HS HT].
  generalize dependent T. induction HS; intros U H1.
  - assumption.
  - apply multi_step with T2.
    + assumption.
    + apply IHHS. assumption.
Qed.

Lemma multi_step_implies_tyeq : 
  forall S T, multi type_eval_step S T -> S === T.
Proof.
  intros. induction H.
  - apply multi_refl.
  - apply multi_step with T2.
    + left. assumption.
    + apply IHmulti.
Qed.


(* Renaming *)
Lemma renTm_typing : forall Delta Gamma t T,
  <[ Delta | Gamma |-- t \in T ]> ->
  forall Gamma' xi,
  (forall x S, nth_error Gamma x = Some S ->
              nth_error Gamma' (xi x) = Some S) ->
  <[ Delta | Gamma' |-- {ren_Tm id xi t} \in T ]> .
Proof.
  intros Delta Gamma t T H.
  induction H using has_type_ind2; intros Gamma' xi Hxi; asolve.
  - apply T_Var. apply Hxi. assumption.
  - apply T_Abs; try assumption.
    apply IHhas_type. intros. destruct x.
    + assumption.
    + simpl in *. apply Hxi. assumption.
  - eapply T_App.
    + apply IHhas_type1. assumption.
    + apply IHhas_type2. assumption.
  - eapply T_TAbs; try reflexivity.
    subst GammaS.
    rewrite extRen_Tm with (zeta_Ty:=id) (zeta_Tm:=xi); dauto.
    apply IHhas_type. intros.
    rewrite nth_error_map in *.
    destruct (nth_error Gamma x) as [S'|] eqn: EqGx;
    try discriminate.
    rewrite Hxi with (S:=S'); try assumption.
  - eapply T_TApp.
    + apply IHhas_type. assumption.
    + assumption.
    + assumption.
  - eapply T_Conv.
    + apply IHhas_type. assumption.
    + assumption.
    + assumption.
  - apply T_Tuple.
    eapply Forall2_map_l; try eassumption.
    intros t T [_ IH]. apply IH. assumption.
  - eapply T_Proj.
    + apply IHhas_type. assumption.
    + assumption.
  - eapply T_Inj.
    + apply IHhas_type. assumption.
    + assumption.
    + assumption.
  - eapply T_Case.
    + apply IHhas_type. assumption.
    + eapply Forall2_map_l; try eassumption.
      intros t Ti [_ IH]. apply IH. assumption.
    + assumption.
  - apply T_Unit.
Qed.

Lemma renTy_kinding : forall Delta T K,
  <[[ Delta |-- T \in K ]]> ->
  forall Delta' xi,
  (forall X J, nth_error Delta X = Some J ->
              nth_error Delta' (xi X) = Some J) ->
  <[[ Delta' |-- {ren_Ty xi T} \in K ]]>.
Proof.
  intros Delta T K H.
  induction H using has_kind_ind2; intros Delta' xi HD; asolve;
  try (econstructor; auto).
  - apply IHhas_kind.
    intros. destruct X; simpl; auto.
  - apply IHhas_kind.
    intros. destruct X; simpl; auto.
  - eapply Forall_map_l; try eassumption.
    intros T [_ IH]. apply IH. assumption.
  - eapply Forall_map_l; try eassumption.
    intros T [_ IH]. apply IH. assumption.
Qed.

Lemma renTy_tyeval : forall T1 T2,
  T1 ==> T2 ->
  forall xi,
  (ren_Ty xi T1) ==> (ren_Ty xi T2).
Proof.
  intros T1 T2 H. induction H using type_eval_step_ind2; intros; asolve;
  try (constructor;
       try apply IHtype_eval_step;
       try apply IHtype_eval_step1;
       try apply IHtype_eval_step2
    ).
  - subst S. asolve. eapply TST_Red.
    + eapply IHtype_eval_step1.
    + eapply IHtype_eval_step2.
    + asolve. apply ext_Ty. intros. destruct x; asolve.
  - eapply Forall2_map_lr; try eassumption.
    intros T S1 [_ IH]. apply IH.
  - eapply Forall2_map_lr; try eassumption.
    intros T S1 [_ IH]. apply IH.
Qed.

Lemma renTy_tyeq : forall T1 T2,
  T1 === T2 ->
  forall xi,
  (ren_Ty xi T1) === (ren_Ty xi T2).
Proof.
  intros T1 T2 H. induction H; intros; asolve.
  - apply multi_refl.
  - apply multi_step with (T2:=ren_Ty xi T2).
    + destruct H; [left | right]; apply renTy_tyeval; assumption.
    + apply IHmulti.
Qed.

Lemma renTy_typing : forall Delta Gamma t T,
  <[ Delta | Gamma |-- t \in T ]> ->
  forall Gamma' Delta' xi,
  (forall x S, nth_error Gamma x = Some S ->
              nth_error Gamma' x = Some (ren_Ty xi S)) ->
  (forall X K, nth_error Delta X = Some K ->
              nth_error Delta' (xi X) = Some K) ->
  <[ Delta' | Gamma' |-- {ren_Tm xi id t} \in {ren_Ty xi T} ]>.
Proof.
  intros Delta Gamma t T H.
  induction H using has_type_ind2; intros Gamma' Delta' xi HG HD; asolve.
  - apply T_Var. apply HG. assumption.
  - eapply T_Abs.
    + eapply renTy_kinding; eassumption.
    + erewrite extRen_Tm.
      * apply IHhas_type.
        { intros x U Hx. destruct x; simpl; simpl in Hx.
          - inversion Hx. reflexivity.
          - apply HG. assumption. }
        { intros. apply HD. assumption. }
      * reflexivity.
      * intros. destruct x; auto.
  - eapply T_App.
    + apply IHhas_type1; assumption.
    + apply IHhas_type2; assumption.
  - eapply T_TAbs; try reflexivity.
    subst GammaS. apply IHhas_type.
    + intros x U Hx. rewrite nth_error_map in *.
      destruct (nth_error Gamma x) as [S'|] eqn: EqGx;
      try discriminate. simpl in Hx. inversion Hx.
      rewrite HG with (S:=S'); try assumption.
      asolve.
    + intros. destruct X; auto.
      simpl in *. auto.
  - simpl in IHhas_type.
    eapply T_TApp with (K:=K);
    unfold sigma_ty_one in *; subst T1';
    try apply IHhas_type.
    + asolve.
    + auto.
    + asolve. apply ext_Ty. intros. destruct x; asolve.
    + eapply renTy_kinding; eassumption.
  - eapply T_Conv.
    + apply IHhas_type; assumption.
    + apply renTy_tyeq. assumption.
    + eapply renTy_kinding; eassumption.
  - apply T_Tuple.
    eapply Forall2_map_lr; try eassumption.
    intros t T [_ IH]. apply IH; assumption.
  - eapply T_Proj.
    + apply IHhas_type; assumption.
    + rewrite nth_error_map. rewrite H0. reflexivity.
  - eapply T_Inj.
    + apply IHhas_type; assumption.
    + rewrite nth_error_map. rewrite H0. reflexivity.
    + apply renTy_kinding with (T := <{{ Sum Ts }}>) (Delta := Delta); assumption.
  - eapply T_Case.
    + apply IHhas_type; assumption.
    + eapply Forall2_map_lr; try eassumption.
      intros t Ti [_ IH]. apply IH; assumption.
    + eapply renTy_kinding; eassumption.
  - apply T_Unit.
Qed.

(* substitution *)
Lemma tmsubst_preserves_typing :
  forall Delta Gamma t T,
  <[ Delta | Gamma |-- t \in T ]> ->
  forall Gamma' sigma,
  (forall x S, nth_error Gamma x = Some S -> <[ Delta | Gamma' |-- {sigma x} \in S ]>) ->
  <[ Delta | Gamma' |-- {subst_Tm id sigma t} \in T ]>.
Proof.
  intros Delta Gamma t T.
  intro H. induction H using has_type_ind2; intros Gamma' sigma Hsig; asolve.
  - apply T_Abs; try assumption.
    apply IHhas_type. intros. destruct x.
    + apply T_Var. assumption.
    + apply renTm_typing with (Gamma').
      * simpl in H1. apply Hsig. assumption.
      * intros. simpl. assumption.
  - apply T_App with (T1:=T1).
    + apply IHhas_type1; assumption.
    + apply IHhas_type2; assumption.
  - eapply T_TAbs; try reflexivity.
    erewrite ext_Tm with (tau_Ty:=id); try reflexivity; dauto.
    apply IHhas_type. intros x U Hx.
    subst GammaS. rewrite nth_error_map in Hx.
    destruct (nth_error Gamma x) as [S'|] eqn: EqGx; try discriminate.
    simpl in Hx. inversion Hx. eapply renTy_typing.
    + apply Hsig. assumption.
    + intros y V Hy. rewrite nth_error_map. rewrite Hy. reflexivity.
    + intros. simpl. assumption.
  - eapply T_TApp; try eassumption.
    apply IHhas_type. assumption.
  - eapply T_Conv; try eassumption.
    apply IHhas_type. assumption.
  - apply T_Tuple.
    eapply Forall2_map_l; try eassumption.
    intros t T [_ IH]. apply IH. assumption.
  - eapply T_Proj; try eassumption.
    apply IHhas_type. assumption.
  - eapply T_Inj; try eassumption.
    apply IHhas_type. assumption.
  - eapply T_Case; try eassumption.
    + apply IHhas_type. assumption.
    + eapply Forall2_map_l; try eassumption.
      intros t Ti [_ IH]. apply IH. assumption.
  - constructor.
Qed.

Lemma tysubst_preserves_kinding :
  forall Delta T K,
  <[[ Delta |-- T \in K ]]> ->
  forall sigma Delta',
  ( forall X J, nth_error Delta X = Some J ->
    <[[ Delta' |-- {sigma X} \in J ]]> ) ->
  <[[ Delta' |-- {subst_Ty sigma T} \in K ]]>.
Proof.
  intros Delta T K H.
  induction H using has_kind_ind2; intros sigma Delta' HD; asolve.
  - apply K_Abs. apply IHhas_kind. intros.
    destruct X.
    + apply K_TVar. assumption.
    + apply renTy_kinding with Delta'.
      * apply HD. assumption.
      * intros. assumption.
  - apply K_App with K2.
    + apply IHhas_kind1. assumption.
    + apply IHhas_kind2. assumption.
  - apply K_Arr.
    + apply IHhas_kind1. assumption.
    + apply IHhas_kind2. assumption.
  - apply K_All. apply IHhas_kind.
    intros. destruct X.
    + apply K_TVar. assumption.
    + apply renTy_kinding with Delta'.
      * apply HD. assumption.
      * intros. assumption.
  - apply K_Prod.
    eapply Forall_map_l; try eassumption.
    intros T [_ IH]. apply IH. assumption.
  - apply K_Sum.
    eapply Forall_map_l; try eassumption.
    intros T [_ IH]. apply IH. assumption.
  - apply K_Unit.
Qed.

Lemma tysubst_preserves_tyeval :
  forall T1 T2,
  T1 ==> T2 ->
  forall sigma,
  (subst_Ty sigma T1) ==> (subst_Ty sigma T2).
Proof.
  intros T1 T2 H. induction H using type_eval_step_ind2; intros; asolve;
  try (constructor;
       try apply IHtype_eval_step;
       try apply IHtype_eval_step1;
       try apply IHtype_eval_step2
    ).
  - apply tyeval_refl.
  - subst S. asolve. eapply TST_Red.
    + eapply IHtype_eval_step1.
    + eapply IHtype_eval_step2.
    + asolve. apply ext_Ty. intros. destruct x; asolve.
      * apply ext_Ty. intros x. rewrite renRen_Ty. asolve.
      * asolve.
  - eapply Forall2_map_lr; try eassumption.
    intros T S1 [_ IH]. apply IH.
  - eapply Forall2_map_lr; try eassumption.
    intros T S1 [_ IH]. apply IH.
Qed.

Lemma tysubst_preserves_tyeq :
  forall T1 T2,
  T1 === T2 ->
  forall sigma,
  (subst_Ty sigma T1) === (subst_Ty sigma T2).
Proof.
  intros T1 T2 H. induction H; intros.
  - apply multi_refl.
  - apply multi_step with (T2:=subst_Ty sigma T2).
    + destruct H; [left|right]; apply tysubst_preserves_tyeval;
      assumption.
    + apply IHmulti.
Qed.

Lemma tysubst_preserves_typing :
  forall Delta Gamma t T,
  <[ Delta | Gamma |-- t \in T ]> ->
  forall sigma Gamma',
  ( forall x U, nth_error Gamma x = Some U ->
    nth_error Gamma' x = Some (subst_Ty sigma U) ) ->
  forall Delta',
  ( forall X K, nth_error Delta X = Some K ->
    <[[ Delta' |-- {sigma X} \in K ]]> ) ->
  <[ Delta' | Gamma' |-- {subst_Tm sigma id t} \in {subst_Ty sigma T} ]>.
Proof.
  intros Delta Gamma t T H.
  induction H using has_type_ind2; intros sigma Gamma' HG Delta' HD; asolve.
  - apply T_Var. apply HG. apply H.
  - apply T_Abs.
    + apply tysubst_preserves_kinding with Delta; assumption.
    + asimpl. rewrite ext_Tm with (tau_Ty:=sigma) (tau_Tm:=id).
      * apply IHhas_type.
        { intros. destruct x.
          - simpl. inversion H1. reflexivity.
          - simpl. simpl in H1. apply HG. assumption. }
        { assumption. }
      * reflexivity.
      * intro x. destruct x; auto.
  - apply T_App with (subst_Ty sigma T1).
    + apply IHhas_type1; assumption.
    + apply IHhas_type2; assumption.
  - apply T_TAbs with (map (ren_Ty S) Gamma'); try reflexivity.
    subst GammaS. apply IHhas_type.
    + intros. rewrite nth_error_map in *.
      destruct (nth_error Gamma x) as [U'|] eqn: EqGx; try discriminate.
      simpl in H0. rewrite (HG x U' EqGx). simpl. f_equal.
      inversion H0. asolve.
    + intros. destruct X.
      * apply K_TVar. assumption.
      * apply renTy_kinding with Delta'.
        { apply HD. assumption. }
        { intros. assumption. }
  - apply T_TApp with (K:=K) (T1:=(subst_Ty (up_Ty_Ty sigma) T1)).
    + apply IHhas_type.
      * intros. apply HG. assumption.
      * assumption.
    + subst T1'. asolve. apply ext_Ty. intros.
      destruct x; asolve.
      symmetry. apply idSubst_Ty. reflexivity.
    + apply tysubst_preserves_kinding with Delta; assumption.
  - eapply T_Conv.
    + apply IHhas_type; assumption.
    + apply tysubst_preserves_tyeq. assumption.
    + apply tysubst_preserves_kinding with Delta; assumption.
  - apply T_Tuple.
    eapply Forall2_map_lr; try eassumption.
    intros t T [_ IH]. apply IH; assumption.
  - eapply T_Proj.
    + apply IHhas_type; assumption.
    + rewrite nth_error_map. rewrite H0. reflexivity.
  - eapply T_Inj.
    + apply IHhas_type; assumption.
    + rewrite nth_error_map. rewrite H0. reflexivity.
    + apply tysubst_preserves_kinding with (T := <{{ Sum Ts }}>) (Delta := Delta);
      assumption.
  - eapply T_Case.
    + apply IHhas_type; assumption.
    + eapply Forall2_map_lr; try eassumption.
      intros t Ti [_ IH]. apply IH; assumption.
    + apply tysubst_preserves_kinding with Delta; assumption.
  - apply T_Unit.
Qed.

Lemma tysubst_tyeval_lemma :
  forall T T',
  T ==> T' ->
  forall sigma sigma',
  (forall n, (sigma n) ==> (sigma' n)) ->
  subst_Ty sigma T ==> subst_Ty sigma' T'.
Proof.
  intros T T' H. induction H using type_eval_step_ind2; intros; asolve.
  - constructor.
  - constructor. apply IHtype_eval_step. intros. destruct n.
    + constructor.
    + apply renTy_tyeval. apply H0.
  - constructor; [apply IHtype_eval_step1 | apply IHtype_eval_step2]; assumption.
  - eapply TST_Red with (S1:=(subst_Ty (
                                fun n : nat => match n with
                                  | 0 => 0
                                  | Datatypes.S n' => ren_Ty Datatypes.S (sigma' n')
                                end
                              ) S1)).
    + eapply IHtype_eval_step1. intros. destruct n.
      * constructor.
      * apply renTy_tyeval. apply H2.
    + apply IHtype_eval_step2. eassumption.
    + subst S. asolve. apply ext_Ty. intros. destruct x;  asolve.
      * apply ext_Ty. intros. rewrite renRen_Ty. asolve.
      * symmetry. apply idSubst_Ty. reflexivity.
  - constructor; [apply IHtype_eval_step1 | apply IHtype_eval_step2]; assumption.
  - constructor. apply IHtype_eval_step. intros. destruct n.
    + constructor.
    + apply renTy_tyeval. apply H0.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros T1 T2 [_ IH]. apply IH. assumption.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros T1 T2 [_ IH]. apply IH. assumption.
Qed.

(* Regularity *)
Lemma regularity :
  forall Delta Gamma t T,
  <[ Delta | Gamma |-- t \in T ]> ->
  wf Delta Gamma ->
  <[[ Delta |-- T \in * ]]>.
Proof.
  intros Delta Gamma t T H.
  induction H using has_type_ind2; intros HW.
  - apply HW with x. assumption.
  - apply K_Arr.
    + assumption.
    + apply IHhas_type. intros x U HU. destruct x.
      * simpl in HU. inversion HU. subst. assumption.
      * simpl in HU. apply HW with x. assumption.
  - apply IHhas_type1 in HW. inversion HW. assumption.
  - apply K_All. apply IHhas_type. intros x U HU.
    subst GammaS. rewrite nth_error_map in HU.
    destruct (nth_error Gamma x) as [V|] eqn: EqGx; try discriminate.
    simpl in HU. inversion HU. apply renTy_kinding with Delta.
    + apply HW with x. assumption.
    + intros. simpl. assumption.
  - apply IHhas_type in HW. inversion HW. subst T1'.
    unfold ty_ty_betared. asolve. unfold sigma_ty_one.
    apply tysubst_preserves_kinding with (K::Delta).
    + assumption.
    + intros X J HJ. destruct X; simpl.
      * rewrite renRen_Ty. asolve. simpl in HJ. inversion HJ. subst.
        assumption.
      * apply K_TVar. assumption.
  - assumption.
  - apply K_Prod.
    eapply Forall2_Forall_r; try eassumption.
    intros t T [_ IH]. apply IH. assumption.
  - apply IHhas_type in HW. inversion HW.
    apply Forall_nth_error with (xs := Ts) (i := i) (x := Ti); assumption.
  - assumption.
  - assumption.
  - apply K_Unit.
Qed.

(* Confluence *)
Lemma tytybetared_tyeval_lemma :
  forall S1 S2 T1 T2,
    (S1 ==> T1) ->
    (S2 ==> T2) ->
    ty_ty_betared S1 S2 ==> ty_ty_betared T1 T2.
Proof.
  intros. unfold ty_ty_betared.
  apply renTy_tyeval. apply tysubst_tyeval_lemma.
  - assumption.
  - intros. destruct n; unfold sigma_ty_one; asolve.
    + apply renTy_tyeval. assumption.
    + constructor.
Qed.
  
Lemma confluence_single :
  forall S T U,
    (S ==> T) /\ (S ==> U) ->
    exists V, (T ==> V) /\ (U ==> V).
Proof.
  intros. destruct H as [HT HU].
  generalize dependent U. induction HT using type_eval_step_ind2; intros;
  try (inversion HU; eexists; split; constructor; fail).
  - inversion HU. apply IHHT in H2 as [V' [IHT IHU ] ].
    eexists. split; constructor; eassumption.
  - inversion HU.
    + apply IHHT1 in H1 as [V1 [IH11 IH12] ].
      apply IHHT2 in H3 as [V2 [IH21 IH22] ].
      eexists. split; apply TST_App; eassumption.
    + subst U.
      rename S into U, S0 into U11, S3 into U2, T0 into T11. 
      assert (HT1': T1 ==> <{{ \:: K, U11 }}>); subst T1.
      { constructor. assumption. }
      inversion HT1. rename S0 into S11. subst S1.
      apply IHHT1 in HT1' as [V1 [IH11 IH12] ].
      apply IHHT2 in H2 as [V2 [IH21 IH22] ].
      inversion IH11. rename S1 into V11. subst V1.
      exists (ty_ty_betared V11 V2). split.
      * eapply TST_Red; try eassumption. reflexivity.
      * inversion IH12.
        apply tytybetared_tyeval_lemma; assumption.
  - inversion HU.
    + subst S.
      rename S0 into U1, S3 into U2, T1 into T11, S1 into S11.
      inversion H2. rename S1 into U11. subst U1.
      apply IHHT1 in H7 as [V11 [IH11 IH12] ].
      apply IHHT2 in H4 as [V2 [IH21 IH22] ].
      exists (ty_ty_betared V11 V2). split.
      * apply tytybetared_tyeval_lemma; assumption.
      * eapply TST_Red; try eassumption. reflexivity.
    + rename S0 into U1, S3 into U2.
      apply IHHT1 in H3 as [V1 [IH11 IH12] ].
      apply IHHT2 in H5 as [V2 [IH21 IH22] ].
      exists (ty_ty_betared V1 V2). split.
      * subst S. apply tytybetared_tyeval_lemma; assumption.
      * subst U. apply tytybetared_tyeval_lemma; assumption.
  - inversion HU.
    apply IHHT1 in H1 as [V1 [IH11 IH12] ].
    apply IHHT2 in H3 as [V2 [IH21 IH22] ].
    eexists. split; apply TST_Arr; eassumption.
  - inversion HU.
    apply IHHT in H2 as [V [IH1 IH2] ].
    eexists. split; apply TST_All; eassumption.
  - inversion HU. subst.
    assert (HV: exists Vs, Forall2 type_eval_step Ss Vs /\ Forall2 type_eval_step Ss0 Vs).
    + eapply Forall2_confluence.
      * apply H.
      * apply H1.
      * intros T S1 S2 [_ IH] HS2. apply IH. assumption.
    + destruct HV as [Vs [HV1 HV2] ].
      exists <{{ Prod Vs }}>. split; constructor; assumption.
  - inversion HU. subst.
    assert (HV: exists Vs, Forall2 type_eval_step Ss Vs /\ Forall2 type_eval_step Ss0 Vs).
    + eapply Forall2_confluence.
      * apply H.
      * apply H1.
      * intros T S1 S2 [_ IH] HS2. apply IH. assumption.
    + destruct HV as [Vs [HV1 HV2] ].
      exists <{{ Sum Vs }}>. split; constructor; assumption.
Qed.    

Lemma confluence_multi_single : 
  forall S T U,
  multi type_eval_step S T /\ (S ==> U) ->
  exists V, (T ==> V) /\ multi type_eval_step U V.
Proof.                                
  intros. destruct H as [HT HU].
  generalize dependent U. induction HT; intros.
  - exists U. split.
    + assumption.
    + constructor.
  - assert (HV': exists V', (T2==>V') /\ (U==>V')) .
    + eapply confluence_single; split; eassumption.
    + destruct HV' as [V' [HV'1 HV'2] ].
      apply IHHT in HV'1 as [V0 [HV'11 HV'12 ] ].
      exists V0. split.
      * assumption.
      * econstructor; eassumption.
Qed.

Lemma confluence_multi : 
  forall S T U,
    multi type_eval_step S T /\ multi type_eval_step S U ->
    exists V, multi type_eval_step T V /\ multi type_eval_step U V.
  
Proof.
  intros. destruct H as [HT HU].
  generalize dependent U. induction HT; intros.
  - exists U. split. + assumption. + constructor.
  - assert (HV': exists V', ((U ==> V') /\ multi type_eval_step T2 V')).
    + apply confluence_multi_single with T1. split; assumption.
    + destruct HV' as [V' [HV'1 HV'2] ].
      apply IHHT in HV'2 as [V0 [HV'11 HV'12 ] ].
      exists V0. split.
      * assumption.
      * econstructor; eassumption.
Qed.

Lemma tyeq_implies_confluence :
  forall S T,
    (S === T) ->
    exists U, multi type_eval_step S U /\ multi type_eval_step T U.
Proof.
  intros. induction H.
  - exists T. split; constructor.
  - destruct IHmulti as [U' [IH2 IH3] ].
    destruct H.
    + exists U'. split.
      * econstructor; eassumption.
      * assumption.
    + assert (exists V, (U' ==> V) /\ multi type_eval_step T1 V).
      * apply confluence_multi_single with T2. split; assumption.
      * destruct H1 as [V [HU HT3] ]. exists V. split; try assumption.
        eapply tyeval_append. split; eassumption.
Qed.
  
(* TmAbs invesion *)
Lemma tyeval_preserves_type_form_fun :
  forall S1 S2 T, 
  multi type_eval_step <{{S1 -> S2}}> T ->
  exists T1 T2,
  T = <{{T1 -> T2}}> /\ (multi type_eval_step S1 T1) /\ (multi type_eval_step S2 T2).
Proof.
  intros. remember <{{S1 -> S2}}> as S.
  generalize dependent HeqS. generalize dependent S2. generalize dependent S1.
  induction H; intros.
  - exists S1, S2; repeat split; try assumption; apply multi_refl.
  - rename T1 into S, T2 into U, T3 into T.
    subst S. inversion H.
    + rename S0 into U1. symmetry in H4. subst T1 T2.
      apply IHmulti in H4 as [T1 [T2 [HT [H1 H2] ] ] ].
      exists T1, T2. repeat split; try assumption.
      * apply multi_step with U1; assumption. 
      * apply multi_step with S3; assumption.
Qed.

Lemma invert_tyeq_fun : 
  forall S1 S2 T1 T2, 
  <{{S1 -> S2}}> === <{{T1 -> T2}}> ->
  (S1 === T1) /\ (S2 === T2).
Proof.
  intros. apply tyeq_implies_confluence in H as [U [H1 H2] ]. 
  apply tyeval_preserves_type_form_fun in H1 as [U1 [U2 [HU [H11 H12] ] ] ].
  apply tyeval_preserves_type_form_fun in H2 as [V1 [V2 [HV [H21 H22] ] ] ].
  subst U. inversion HV. subst V1 V2. clear HV. split;
  eapply tyeq_trans; split; [ | apply tyeq_sym | | apply tyeq_sym ];
  apply multi_step_implies_tyeq; eassumption.
Qed.


Lemma invert_typing_abs :
  forall Delta Gamma S1 t1 T,
  <[ Delta | Gamma |-- \:S1, t1 \in T ]> ->
  forall T1 T2,
  T === <{{ T1 -> T2 }}> ->
  <[[ Delta |-- T1 -> T2 \in * ]]> ->
  (S1 === T1) /\ <[[ Delta |-- S1 \in * ]]> /\ <[ Delta | S1 :: Gamma |-- t1 \in T2 ]>.
Proof.
  intros Delta Gamma S1 t1 T H.
  remember <{ \:S1, t1 }> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros.
  - apply invert_tyeq_fun in H1 as [Hl Hr].
    inversion Heqt. subst. repeat split.
    + assumption.
    + assumption.
    + inversion H2. subst. eapply T_Conv; eassumption.
  - apply IHhas_type.
    + assumption.
    + eapply tyeq_trans. split; eassumption.
    + assumption.
Qed.

(* TmTAbs inversion *)
Lemma tyeval_preserves_type_form_all :
  forall K S1 T,
  multi type_eval_step <{{ -/::K, S1 }}> T ->
  exists T1,
  T = <{{ -/::K, T1 }}> /\ (multi type_eval_step S1 T1).
Proof.
  intros. remember <{{ -/::K, S1 }}> as S.
  generalize dependent HeqS. generalize dependent S1.
  induction H; intros.
  - exists S1. repeat split; try assumption; apply multi_refl.
  - rename T1 into S, T2 into U, T3 into T.
    subst S. inversion H; subst.
    destruct (IHmulti S0 eq_refl) as [T1 [HT Hm] ].
    exists T1. split; try assumption.
    apply multi_step with S0; assumption.
Qed.

Lemma invert_tyeq_all :
  forall K J S T,
  <{{ -/::K , S }}> === <{{ -/::J, T }}> ->
  K = J /\ (S === T).
Proof.
  intros. apply tyeq_implies_confluence in H as [U [H1 H2] ].
  apply tyeval_preserves_type_form_all in H1 as [U1 [HU H1'] ].
  apply tyeval_preserves_type_form_all in H2 as [V1 [HV H2'] ].
  subst U. inversion HV. subst V1 J. clear HV. split.
  - reflexivity.
  - eapply tyeq_trans. split; [ | apply tyeq_sym ];
    apply multi_step_implies_tyeq; eassumption.
Qed.

Lemma invert_typing_tyabs :   
  forall Delta Gamma J t1 T,
  <[ Delta | Gamma |-- \::J, t1 \in T ]> ->
  forall K T1,
  T === <{{ -/::K, T1 }}> ->
  <[[ Delta |-- -/::K, T1 \in * ]]> ->
  K = J /\ <[ J :: Delta | map (ren_Ty S) Gamma |-- t1 \in T1 ]>.
Proof.
  intros Delta Gamma J t1 T H.
  remember <{ \::J, t1 }> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros.
  - inversion Heqt. apply invert_tyeq_all in H1 as [HK HT].
    subst. split.
    + reflexivity.
    + inversion H2. subst. eapply T_Conv; eassumption.
  - apply IHhas_type.
    + assumption.
    + eapply tyeq_trans. split; eassumption.
    + assumption.
Qed.

(* TmTuple inversion *)
Lemma tyeval_preserves_type_form_prod :
  forall Ss T,
  multi type_eval_step <{{ Prod Ss }}> T ->
  exists Ts,
  T = <{{ Prod Ts }}> /\ Forall2 (multi type_eval_step) Ss Ts.
Proof.
  intros. remember <{{ Prod Ss }}> as S.
  generalize dependent HeqS. generalize dependent Ss.
  induction H; intros.
  - exists Ss. split.
    + assumption.
    + apply Forall2_refl. intros. apply multi_refl.
  - rename T1 into S, T2 into U, T3 into T.
    subst S. inversion H; subst.
    destruct (IHmulti Ss0 eq_refl) as [Ts [HT Hm] ].
    exists Ts. split; try assumption.
    eapply Forall2_trans.
    + eassumption.
    + eassumption.
    + intros. apply multi_step with y; assumption.
Qed.

Lemma invert_tyeq_prod :
  forall Ss Ts,
  <{{ Prod Ss }}> === <{{ Prod Ts }}> ->
  Forall2 type_eq Ss Ts.
Proof.
  intros. apply tyeq_implies_confluence in H as [U [H1 H2] ].
  apply tyeval_preserves_type_form_prod in H1 as [Us [HU H1'] ].
  apply tyeval_preserves_type_form_prod in H2 as [Vs [HV H2'] ].
  subst U. inversion HV. subst Vs. clear HV.
  eapply Forall2_trans with (R2 := fun U T => multi type_eval_step T U).
  - apply H1'.
  - eapply Forall2_flip.
    + apply H2'.
    + intros. assumption.
  - intros T1 U T2 HT1 HT2.
    eapply tyeq_trans. split; [ | apply tyeq_sym ];
    apply multi_step_implies_tyeq; eassumption.
Qed.

Lemma invert_typing_tuple :
  forall Delta Gamma ts T,
  <[ Delta | Gamma |-- tuple ts \in T ]> ->
  forall Ts,
  T === <{{ Prod Ts }}> ->
  <[[ Delta |-- Prod Ts \in * ]]> ->
  Forall2 (has_type Delta Gamma) ts Ts.
Proof.
  intros Delta Gamma ts T H.
  remember <{ tuple ts }> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros.
  - apply IHhas_type.
    + assumption.
    + eapply tyeq_trans. split; eassumption.
    + assumption.
  - inversion Heqt. subst.
    apply invert_tyeq_prod in H0. inversion H1. subst.
    eapply Forall2_trans.
    + eassumption.
    + apply Forall2_Forall_r_and; eassumption.
    + intros t T1 T2 Ht [HT HK]. eapply T_Conv; eassumption.
Qed.

(* TmInj inversion *)
Lemma tyeval_preserves_type_form_sum :
  forall Ss T,
  multi type_eval_step <{{ Sum Ss }}> T ->
  exists Ts,
  T = <{{ Sum Ts }}> /\ Forall2 (multi type_eval_step) Ss Ts.
Proof.
  intros. remember <{{ Sum Ss }}> as S.
  generalize dependent HeqS. generalize dependent Ss.
  induction H; intros.
  - exists Ss. split.
    + assumption.
    + apply Forall2_refl. intros. apply multi_refl.
  - rename T1 into S, T2 into U, T3 into T.
    subst S. inversion H; subst.
    destruct (IHmulti Ss0 eq_refl) as [Ts [HT Hm] ].
    exists Ts. split; try assumption.
    eapply Forall2_trans.
    + eassumption.
    + eassumption.
    + intros. apply multi_step with y; assumption.
Qed.

Lemma invert_tyeq_sum :
  forall Ss Ts,
  <{{ Sum Ss }}> === <{{ Sum Ts }}> ->
  Forall2 type_eq Ss Ts.
Proof.
  intros. apply tyeq_implies_confluence in H as [U [H1 H2] ].
  apply tyeval_preserves_type_form_sum in H1 as [Us [HU H1'] ].
  apply tyeval_preserves_type_form_sum in H2 as [Vs [HV H2'] ].
  subst U. inversion HV. subst Vs. clear HV.
  eapply Forall2_trans with (R2 := fun U T => multi type_eval_step T U).
  - apply H1'.
  - eapply Forall2_flip.
    + apply H2'.
    + intros. assumption.
  - intros T1 U T2 HT1 HT2.
    eapply tyeq_trans. split; [ | apply tyeq_sym ];
    apply multi_step_implies_tyeq; eassumption.
Qed.

Lemma invert_typing_inj :
  forall Delta Gamma i v T,
  <[ Delta | Gamma |-- inj i v \in T ]> ->
  forall Ts,
  T === <{{ Sum Ts }}> ->
  <[[ Delta |-- Sum Ts \in * ]]> ->
  exists Ti, nth_error Ts i = Some Ti /\ <[ Delta | Gamma |-- v \in Ti ]>.
Proof.
  intros Delta Gamma i v T H.
  remember <{ inj i v }> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros.
  - apply IHhas_type.
    + assumption.
    + eapply tyeq_trans. split; eassumption.
    + assumption.
  - inversion Heqt. subst.
    apply invert_tyeq_sum in H2. inversion H3. subst.
    destruct (Forall2_nth_error_l _ _ _ _ _ _ _ H2 H0) as [Ti' [HTi' HT] ].
    exists Ti'. split.
    + assumption.
    + eapply T_Conv.
      * eassumption.
      * assumption.
      * apply Forall_nth_error with (xs := Ts0) (i := i) (x := Ti'); assumption.
Qed.


(* Preservation *)
Theorem preservation :
  forall Delta Gamma t T,
  <[ Delta | Gamma |-- t \in T ]> ->
  wf Delta Gamma ->
  forall t',
  t --> t' ->
  <[ Delta | Gamma |-- t' \in T ]>.
Proof.
  intros Delta Gamma t T H HW. induction H using has_type_ind2; intros.
  - inversion H0.
  - inversion H1.
  - inversion H1.
    + asolve. unfold sigma_tm_one. subst t1.
      apply invert_typing_abs with (T1:=T1) (T2:=T2) in H as [HT1 [HK Ht] ].
      * apply tmsubst_preserves_typing with (Gamma:=(T::Gamma)).
        { apply Ht. }
        { intros. destruct x; simpl.
          - rewrite renRen_Tm. asolve.
            simpl in H. inversion H. subst S. 
            eapply T_Conv.
            + eassumption.
            + apply tyeq_sym; assumption.
            + assumption.
          - apply T_Var. assumption. }
      * apply multi_refl.
      * eapply regularity; eassumption.
    + apply T_App with T1.
      * apply IHhas_type1; assumption.
      * assumption.
    + apply T_App with T1.
      * assumption.
      * apply IHhas_type2; assumption.
  - inversion H1.
  - inversion H2.
    + subst. asolve. unfold sigma_ty_one.
      apply invert_typing_tyabs with (K:=K) (T1:=T1) in H as [HK Ht].
      * eapply tysubst_preserves_typing.
        { apply Ht. }
        { intros. rewrite nth_error_map in H.
          destruct (nth_error Gamma x) as [V|]; try discriminate.
          simpl in H. inversion H.
          f_equal. asolve. rewrite idSubst_Ty; try reflexivity. }
        { intros. destruct X; simpl. 
          - rewrite renRen_Ty. asolve. simpl in H. inversion H. subst.
            assumption. 
          - apply K_TVar. assumption. }
      * apply multi_refl.
      * eapply regularity; eassumption.
    + eapply T_TApp; try eassumption.
      * apply IHhas_type; assumption.
  - eapply T_Conv.
    + apply IHhas_type; assumption.
    + assumption.
    + assumption.
  - inversion H0. subst.
    apply T_Tuple.
    eapply Forall2_replace.
    + eassumption.
    + intros t0 T0 [Ht _]. assumption.
    + intros T0 [_ IH]. apply IH; assumption.
  - inversion H1; subst.
    + apply invert_typing_tuple with (Ts:=Ts) in H.
      * destruct (Forall2_nth_error_l _ _ _ _ _ _ _ H H6) as [Ti' [HTi' Ht] ].
        rewrite H0 in HTi'. inversion HTi'. subst. assumption.
      * apply multi_refl.
      * eapply regularity; eassumption.
    + eapply T_Proj.
      * apply IHhas_type; assumption.
      * assumption.
  - inversion H2; subst.
    eapply T_Inj.
    + apply IHhas_type; assumption.
    + assumption.
    + assumption.
  - inversion H2; subst.
    + apply invert_typing_inj with (Ts:=Ts) in H as [Ti [HTi Hv] ].
      * destruct (Forall2_nth_error_l _ _ _ _ _ _ _ H0 H7) as [Ti' [HTi' [Ht _] ] ].
        rewrite HTi in HTi'. inversion HTi'. subst.
        eapply T_App.
        { eassumption. }
        { assumption. }
      * apply multi_refl.
      * eapply regularity; eassumption.
    + eapply T_Case.
      * apply IHhas_type; assumption.
      * eapply Forall2_impl; try eassumption.
        intros t Ti [Ht _]. assumption.
      * assumption.
  - inversion H.
Qed.

(* Progress *)
Lemma tyeval_type_form :
  forall T U f,
  T ==> U ->
  ty_form_of_type T = Some f ->
  ty_form_of_type U = Some f.
Proof.
  intros T U f H. destruct H; simpl; intros; try discriminate; assumption.
Qed.

Lemma multi_tyeval_type_form :
  forall T U f,
  multi type_eval_step T U ->
  ty_form_of_type T = Some f ->
  ty_form_of_type U = Some f.
Proof.
  intros T U f H. induction H; intros.
  - assumption.
  - apply IHmulti. apply tyeval_type_form with T1; assumption.
Qed.

Lemma tyeq_type_form :
  forall T U f1 f2,
  T === U ->
  ty_form_of_type T = Some f1 ->
  ty_form_of_type U = Some f2 ->
  f1 = f2.
Proof.
  intros T U f1 f2 H HT HU.
  apply tyeq_implies_confluence in H as [V [H1 H2] ].
  apply multi_tyeval_type_form with (f := f1) in H1; try assumption.
  apply multi_tyeval_type_form with (f := f2) in H2; try assumption.
  rewrite H1 in H2. inversion H2. reflexivity.
Qed.

Lemma typing_tyeq_canonical_forms_agree :
  forall Delta Gamma t T f1,
  <[ Delta | Gamma |-- t \in T ]> ->
  ty_form_of_term t = Some f1 ->
  forall U f2,
  T === U ->
  ty_form_of_type U = Some f2 ->
  f1 = f2.
Proof.
  intros Delta Gamma t T f1 H.
  induction H; simpl; intros Ht U f2 HU Hf2; try discriminate;
  try (inversion Ht; eapply tyeq_type_form; try eassumption; reflexivity).
  - apply IHhas_type with U; try assumption.
    eapply tyeq_trans. split; eassumption.
Qed.

Lemma typing_canonical_forms_agree :
  forall Delta Gamma t T f1 f2,
  <[ Delta | Gamma |-- t \in T ]> ->
  ty_form_of_term t = Some f1 ->
  ty_form_of_type T = Some f2 ->
  f1 = f2.
Proof.
  intros Delta Gamma t T f1 f2 H Ht HT.
  eapply typing_tyeq_canonical_forms_agree.
  - eassumption.
  - assumption.
  - apply multi_refl.
  - assumption.
Qed.

Lemma list_progress :
  forall ts,
  Forall (fun t => value t \/ exists t', t --> t') ts ->
  Forall value ts \/
  exists vs t t' ts', ts = vs ++ t :: ts' /\ Forall value vs /\ t --> t'.
Proof.
  intros ts H.
  induction H.
  - left. constructor.
  - destruct H as [Hv | [x' Hs] ].
    + destruct IHForall as [Hvs | [vs [t [t' [ts' [Heq [Hvs Hs] ] ] ] ] ] ].
      * left. constructor; assumption.
      * right. subst l. exists (x :: vs), t, t', ts'.
        repeat split; auto.
    + right. exists nil, x, x', l.
      repeat split; auto.
Qed.

Theorem progress :
  forall Delta t T,
  <[ Delta | nil |-- t \in T ]> ->
  value t \/ exists t', t --> t'.
Proof.
  intros Delta t T H.
  remember (@nil Ty) as Gamma.
  generalize dependent HeqGamma.
  induction H using has_type_ind2; intros.
  - subst Gamma. destruct x; discriminate.
  - left. apply v_abs.
  - right. destruct (IHhas_type1 HeqGamma) as [Hv1 | [t1' Hs1] ].
    + destruct (IHhas_type2 HeqGamma) as [Hv2 | [t2' Hs2] ].
      * destruct Hv1;
        try discriminate (typing_canonical_forms_agree _ _ _ _ _ _ H eq_refl eq_refl).
        eexists. apply ST_AppAbs. assumption.
      * eexists. apply ST_App2; eassumption.
    + eexists. apply ST_App1. eassumption.
  - left. apply v_tyabs.
  - right. destruct (IHhas_type HeqGamma) as [Hv1 | [t1' Hs1] ].
    + destruct Hv1;
      try discriminate (typing_canonical_forms_agree _ _ _ _ _ _ H eq_refl eq_refl).
      eexists. apply ST_TAppAbs.
    + eexists. apply ST_TApp. eassumption.
  - apply IHhas_type. assumption.
  - destruct (list_progress ts) as [Hvs | [vs [t [t' [ts' [Heq [Hvs Hs] ] ] ] ] ] ].
    + eapply Forall2_Forall_l;
      try eassumption.
      intros t T [_ IH]. apply IH. assumption.
    + left. apply v_tuple. assumption.
    + right. subst ts. eexists. apply ST_Tuple; eassumption.
  - right. destruct (IHhas_type HeqGamma) as [Hv1 | [t1' Hs1] ].
    + destruct Hv1;
      try discriminate (typing_canonical_forms_agree _ _ _ _ _ _ H eq_refl eq_refl).
      apply invert_typing_tuple with (Ts:=Ts) in H.
      * destruct (Forall2_nth_error_r _ _ _ _ _ _ _ H H0) as [v [Hv _] ].
        eexists. eapply ST_ProjTuple; eassumption.
      * apply multi_refl.
      * eapply regularity.
        { eassumption. }
        { intros x U HU. subst Gamma. destruct x; discriminate. }
    + eexists. apply ST_Proj. eassumption.
  - destruct (IHhas_type HeqGamma) as [Hv1 | [t1' Hs1] ].
    + left. apply v_inj. assumption.
    + right. eexists. apply ST_Inj. eassumption.
  - right. destruct (IHhas_type HeqGamma) as [Hv1 | [t1' Hs1] ].
    + destruct Hv1;
      try discriminate (typing_canonical_forms_agree _ _ _ _ _ _ H eq_refl eq_refl).
      apply invert_typing_inj with (Ts:=Ts) in H as [Ti [HTi Hv] ].
      * destruct (Forall2_nth_error_r _ _ _ _ _ _ _ H0 HTi) as [t [Ht _] ].
        eexists. eapply ST_CaseInj; eassumption.
      * apply multi_refl.
      * eapply regularity.
        { eassumption. }
        { intros x U HU. subst Gamma. destruct x; discriminate. }
    + eexists. apply ST_Case. eassumption.
  - left. apply v_unit.
Qed.
