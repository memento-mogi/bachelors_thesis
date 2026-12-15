From Stdlib Require Import List.
From Common Require Import ListLemmas.
From FSumProd Require Export Definitions.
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
  induction H using typing_ind2; intros Gamma' xi_Ty xi_Tm Hxi; simpl.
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
  - apply T_Tuple.
    eapply Forall2_map_lr; try eassumption.
    intros t T [_ IH]. apply IH. assumption.
  - eapply T_Proj.
    + apply IHtyping. assumption.
    + rewrite nth_error_map. rewrite H0. reflexivity.
  - eapply T_Inj.
    + apply IHtyping. assumption.
    + rewrite nth_error_map. rewrite H0. reflexivity.
  - eapply T_Case.
    + apply IHtyping. assumption.
    + eapply Forall2_map_lr; try eassumption.
      intros t Ti [_ IH]. apply IH. assumption.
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
  induction H using typing_ind2; intros Gamma' sigma_Ty sigma_Tm Hsig; simpl.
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
  - apply T_Tuple.
    eapply Forall2_map_lr; try eassumption.
    intros t T [_ IH]. apply IH. assumption.
  - eapply T_Proj.
    + apply IHtyping. assumption.
    + rewrite nth_error_map. rewrite H0. reflexivity.
  - eapply T_Inj.
    + apply IHtyping. assumption.
    + rewrite nth_error_map. rewrite H0. reflexivity.
  - eapply T_Case.
    + apply IHtyping. assumption.
    + eapply Forall2_map_lr; try eassumption.
      intros t Ti [_ IH]. apply IH. assumption.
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
  induction H using typing_ind2; intros t' Hstep.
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
  - inversion Hstep; subst.
    apply T_Tuple.
    eapply Forall2_replace.
    + eassumption.
    + simpl. intros t0 T0 [Ht _]. assumption.
    + simpl. intros T0 [_ IH]. apply IH. assumption.
  - inversion Hstep; subst.
    + inversion H. subst.
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ H4 H5) as [Ti' [HTi' Ht]].
      rewrite H0 in HTi'. inversion HTi'. subst.
      assumption.
    + eapply T_Proj.
      * apply IHtyping. assumption.
      * assumption.
  - inversion Hstep; subst.
    eapply T_Inj.
    + apply IHtyping. assumption.
    + assumption.
  - inversion Hstep; subst.
    + inversion H; subst.
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ H0 H5) as [Ti' [HTi' [Ht _]]].
      rewrite H7 in HTi'. inversion HTi'; subst.
      eapply T_App.
      * eassumption.
      * assumption.
    + eapply T_Case.
      * apply IHtyping. assumption.
      * eapply Forall2_impl; try eassumption.
        intros t Ti [Ht _]. assumption.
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

Lemma list_progress :
  forall ts,
  Forall (fun t => value t \/ exists t', t --> t') ts ->
  Forall value ts \/
  exists vs t t' ts', ts = vs ++ t :: ts' /\ Forall value vs /\ t --> t'.
Proof.
  intros ts H.
  induction H.
  - left. constructor.
  - destruct H as [Hv | [x' Hs]].
    + destruct IHForall as [Hvs | [vs [t [t' [ts' [Heq [Hvs Hs]]]]]]].
      * left. constructor; assumption.
      * right. subst l. exists (x :: vs), t, t', ts'.
        repeat split; auto.
    + right. exists nil, x, x', l.
      repeat split; auto.
Qed.

(* progress *)
Theorem progress :
  forall t T,
  <[ nil |-- t \in T ]> ->
  value t \/ exists t', t --> t'.
Proof.
  intros t T H.
  remember (@nil Ty) as Gamma eqn:HGamma.
  induction H using typing_ind2; subst Gamma.
  - destruct x; discriminate H.
  - left. apply V_Abs.
  - right.
    destruct (IHtyping1 eq_refl) as [Hv1 | [t1' Hs1]].
    + destruct (IHtyping2 eq_refl) as [Hv2 | [t2' Hs2]].
      * destruct Hv1;
        try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
        eexists. apply EV_LamApp. assumption.
      * eexists. apply EV_AppR; eassumption.
    + eexists. apply EV_AppL; eapply Hs1.
  - left. apply V_TAbs.
  - right.
    destruct (IHtyping eq_refl) as [Hv | [t1' Hs]].
    + destruct Hv;
      try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
      eexists. apply EV_TypeLamApp.
    + eexists. apply EV_TypeApp. eassumption.
  - destruct (list_progress ts) as [Hvs | [vs [t [t' [ts' [Heq [Hvs Hs]]]]]]].
    + eapply Forall2_Forall_l; try eassumption.
      intros t T [_ IH]. apply IH. reflexivity.
    + left. apply V_Tuple. assumption.
    + right. subst ts.
      eexists. apply EV_ProdIntro; eassumption.
  - right.
    destruct (IHtyping eq_refl) as [Hv | [t1' Hs]].
    + destruct Hv;
      try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
      inversion H; subst.
      destruct (Forall2_nth_error_r _ _ _ _ _ _ _ H4 H0) as [v [Hnth _]].
      eexists. eapply EV_ProdElimIntro; eassumption.
    + eexists. apply EV_ProdElim. eassumption.
  - destruct (IHtyping eq_refl) as [Hv | [t1' Hs]].
    + left. apply V_Inj. assumption.
    + right. eexists. apply EV_SumIntro. eassumption.
  - right.
    destruct (IHtyping eq_refl) as [Hv | [t1' Hs]].
    + destruct Hv;
      try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
      inversion H; subst.
      destruct (Forall2_nth_error_r _ _ _ _ _ _ _ H0 H5) as [t [Hnth _]].
      eexists. eapply EV_SumElimIntro; eassumption.
    + eexists. apply EV_SumElimL. eassumption.
  - left. apply V_Unit.
Qed.
