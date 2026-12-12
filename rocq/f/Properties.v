From Stdlib Require Import List.
From F Require Export Definitions.
Require Import core unscoped.

(* renaming/substitution *)
Lemma ren_ty_beta_red : forall T S xi_Ty,
  ren_Ty xi_Ty (ty_beta_red T S) =
  ty_beta_red (ren_Ty (upRen_Ty_Ty xi_Ty) T) (ren_Ty xi_Ty S).
Proof.
  intros T S xi_Ty. unfold ty_beta_red.
  rewrite substRen_Ty, renSubst_Ty.
  apply ext_Ty. intros x. destruct x; simpl; reflexivity.
Qed.

Lemma subst_ty_beta_red : forall T S sigma_Ty,
  subst_Ty sigma_Ty (ty_beta_red T S) =
  ty_beta_red (subst_Ty (up_Ty_Ty sigma_Ty) T) (subst_Ty sigma_Ty S).
Proof.
  intros T S sigma_Ty. unfold ty_beta_red.
  rewrite substSubst_Ty, substSubst_Ty.
  apply ext_Ty. intros x. destruct x; asolve.
Qed.

(* renaming / substitution preserve typing *)
Lemma ren_typing : forall Gamma t T,
  <[ Gamma |-- t \in T ]> ->
  forall Gamma' xi_Ty xi_Tm,
  (forall x S, nth_error Gamma x = Some S ->
               nth_error Gamma' (xi_Tm x) = Some (ren_Ty xi_Ty S)) ->
  <[ Gamma' |-- {ren_Tm xi_Ty xi_Tm t} \in {ren_Ty xi_Ty T} ]>.
Proof.
  intros Gamma t T H.
  induction H; intros Gamma' xi_Ty xi_Tm Hxi; simpl.
  - apply T_Var. apply Hxi. assumption.
  - apply T_Abs. apply IHtyping.
    intros [|x] S Hx; simpl in *.
    + inversion Hx. reflexivity.
    + apply Hxi. assumption.
  - eapply T_App.
    + apply IHtyping1. assumption.
    + apply IHtyping2. assumption.
  - apply T_TAbs. apply IHtyping.
    intros x S Hx. rewrite nth_error_map in *.
    destruct (nth_error Gamma x) as [S'|] eqn:EqG; try discriminate.
    inversion Hx. unfold upRen_Ty_Tm. rewrite (Hxi x S' EqG). asolve.
  - subst T1'. eapply T_TApp.
    + apply IHtyping. assumption.
    + apply ren_ty_beta_red.
  - apply T_Unit.
Qed.

(* substitution lemma *)
Lemma subst_typing : forall Gamma t T,
  <[ Gamma |-- t \in T ]> ->
  forall Gamma' sigma_Ty sigma_Tm,
  (forall x S, nth_error Gamma x = Some S ->
               <[ Gamma' |-- {sigma_Tm x} \in {subst_Ty sigma_Ty S} ]>) ->
  <[ Gamma' |-- {subst_Tm sigma_Ty sigma_Tm t} \in {subst_Ty sigma_Ty T} ]>.
Proof.
  intros Gamma t T H.
  induction H; intros Gamma' sigma_Ty sigma_Tm Hsig; simpl.
  - apply Hsig. assumption.
  - apply T_Abs.  unfold up_Tm_Ty. asolve. 
    apply IHtyping. intros. destruct x; simpl in *.
    + inversion H0. apply T_Var. reflexivity.
    + replace (subst_Ty sigma_Ty S) with (ren_Ty id (subst_Ty sigma_Ty S)) by asolve.
      eapply ren_typing.
      * apply Hsig. assumption.
      * intros y U Hy. asolve.
  - eapply T_App.
    + apply IHtyping1. assumption.
    + apply IHtyping2. assumption.
  - apply T_TAbs. apply IHtyping.
    intros x S Hx. rewrite nth_error_map in Hx.
    destruct (nth_error Gamma x) as [S'|] eqn:EqG; try discriminate.
    inversion Hx.
    replace (subst_Ty (up_Ty_Ty sigma_Ty) (ren_Ty Datatypes.S S')) with (ren_Ty Datatypes.S (subst_Ty sigma_Ty S')) by asolve.
    eapply ren_typing.
    + apply Hsig. eassumption.
    + intros y U Hy. rewrite nth_error_map. change (id y) with y. rewrite Hy. reflexivity.
  - subst T1'. eapply T_TApp.
    + apply IHtyping. assumption.
    + apply subst_ty_beta_red.
  - apply T_Unit.
Qed.

(* preservation *)
Theorem preservation :
  forall Gamma t T,
  <[ Gamma |-- t \in T ]> ->
  forall t',
  t --> t' ->
  <[ Gamma |-- t' \in T ]>.
Proof.
  intros Gamma t T H.
  induction H; intros t' Hstep.
  - inversion Hstep.
  - inversion Hstep.
  - inversion Hstep; subst.
    + unfold tm_tm_betared.
      inversion H; subst.
      rewrite <- (instId'_Ty T2).
      eapply subst_typing.
      * eassumption.
      * intros [|x] S Hx; simpl in *.
        { inversion Hx; subst. rewrite instId'_Ty. assumption. }
        { rewrite instId'_Ty. apply T_Var. assumption. }
    + eapply T_App.
      * apply IHtyping1. assumption.
      * assumption.
    + eapply T_App.
      * eassumption.
      * apply IHtyping2. assumption.
  - inversion Hstep.
  - inversion Hstep; subst.
    + unfold tm_ty_betared.
      inversion H; subst.
      eapply subst_typing.
      * eassumption.
      * intros x S1 Hx. rewrite nth_error_map in Hx.
        destruct (nth_error Gamma x) as [S'|] eqn:EqGx; try discriminate.
        inversion Hx. asolve. apply T_Var. assumption.
    + eapply T_TApp.
      * apply IHtyping. assumption.
      * reflexivity.
  - inversion Hstep.
Qed.

(* canonical forms *)
Lemma typing_canonical_forms_agree :
  forall Gamma t T f1 f2,
  <[ Gamma |-- t \in T ]> ->
  ty_form_of_term t = Some f1 ->
  ty_form_of_type T = Some f2 ->
  f1 = f2.
Proof.
  intros Gamma t T f1 f2 H Ht HT.
  destruct H; simpl in *; try discriminate;
  inversion Ht; inversion HT; reflexivity.
Qed.

(* progress *)
Theorem progress :
  forall t T,
  <[ nil |-- t \in T ]> ->
  value t \/ exists t', t --> t'.
Proof.
  intros t T H.
  remember (@nil Ty) as Gamma eqn:HGamma.
  induction H; subst Gamma.
  - destruct x; discriminate H.
  - left. apply V_Abs.
  - right.
    destruct (IHtyping1 eq_refl) as [Hv1 | [t1' Hs1]].
    + destruct (IHtyping2 eq_refl) as [Hv2 | [t2' Hs2]].
      * destruct Hv1;
        try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
        eexists. apply ST_AppAbs. assumption.
      * eexists. apply ST_App2; eassumption.
    + eexists. apply ST_App1; eapply Hs1.
  - left. apply V_TAbs.
  - right.
    destruct (IHtyping eq_refl) as [Hv | [t1' Hs]].
    + destruct Hv;
      try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
      eexists. apply ST_TAppAbs.
    + eexists. apply ST_TApp. eassumption.
  - left. apply V_Unit.
Qed.
