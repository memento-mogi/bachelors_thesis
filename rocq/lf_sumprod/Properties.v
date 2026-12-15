From Stdlib Require Import List FunctionalExtensionality Relations.
From Common Require Import ListLemmas RelationLemmas.
From LFSumProd Require Export Definitions.

(* Properties *)

(* Renaming kinds *)
Lemma ren_Ki_Pi : forall xi_Tm T K,
  ren_Ki xi_Tm (KiPi T K) = KiPi (ren_Ty xi_Tm T) (ren_Ki (upRen_Tm_Tm xi_Tm) K).
Proof.
  intros. unfold ren_Ki. simpl. rewrite <- rinstInst'_Ty. f_equal. apply ext_Ki. intros [|n]; asolve.
Qed.

Definition typar_append := rt1n_append Ty ty_par.

Lemma par_refl :
  (forall T, T ==>ty T) /\ (forall t, t ==>tm t).
Proof.
  apply Ty_Tm_mutind2; intros; constructor; try assumption;
  apply Forall_Forall2_diag; assumption.
Qed.

Definition typar_refl := proj1 par_refl.

Definition tmpar_refl := proj2 par_refl.

(* Renaming *)
Lemma tm_lookup_tmshift : forall Gamma x,
  tm_lookup (map tmshift_decl Gamma) x = option_map (ren_Ty Datatypes.S) (tm_lookup Gamma x).
Proof.
  intros Gamma. induction Gamma as [|[K|T] Gamma' IH]; intros [|x]; asolve.
Qed.

Lemma ty_lookup_tmshift : forall Gamma X,
  ty_lookup (map tmshift_decl Gamma) X = option_map (ren_Ki Datatypes.S) (ty_lookup Gamma X).
Proof.
  intros Gamma. induction Gamma as [|[K|T] Gamma' IH]; intros [|x]; asolve.
Qed.

Lemma tm_lookup_up_push : forall Gamma Gamma' xi_Tm T,
  (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi_Tm x) = Some (ren_Ty xi_Tm S)) ->
  forall x S,
    tm_lookup (Gamma ,: T) x = Some S ->
    tm_lookup (Gamma' ,: {ren_Ty xi_Tm T}) (upRen_Tm_Tm xi_Tm x) = Some (ren_Ty (upRen_Tm_Tm xi_Tm) S).
Proof.
  intros Gamma Gamma' xi_Tm T Hxi x S Hx.
  destruct x as [|x'].
  - inversion Hx; subst. asolve.
  - simpl in Hx. rewrite tm_lookup_tmshift in Hx.
    destruct (tm_lookup Gamma x') as [S1|] eqn:EqG; try discriminate.
    inversion Hx. asolve.
    rewrite tm_lookup_tmshift. rewrite (Hxi x' S1 EqG). simpl. asolve.
Qed.

Lemma ty_lookup_up_push : forall Gamma Gamma' xi_Tm T,
  (forall X K, ty_lookup Gamma X = Some K -> ty_lookup Gamma' X = Some (ren_Ki xi_Tm K)) ->
  forall X K,
    ty_lookup (Gamma ,: T) X = Some K ->
    ty_lookup (Gamma' ,: {ren_Ty xi_Tm T}) X = Some (ren_Ki (upRen_Tm_Tm xi_Tm) K).
Proof.
  intros Gamma Gamma' xi_Tm T Hxi X K HX.
  simpl in HX. rewrite ty_lookup_tmshift in HX.
  destruct (ty_lookup Gamma X) as [K1|] eqn:EqG; try discriminate.
  inversion HX. simpl. rewrite ty_lookup_tmshift. rewrite (Hxi X K1 EqG).
  asolve.
Qed.

Lemma ren_par :
  (forall t t',
   t ==>tm t' ->
   forall xi_Tm,
   (ren_Tm xi_Tm t) ==>tm (ren_Tm xi_Tm t'))
  /\
  (forall T T',
   T ==>ty T' ->
   forall xi_Tm,
   (ren_Ty xi_Tm T) ==>ty (ren_Ty xi_Tm T')).
Proof.
  apply tm_ty_par_mutind2; intros; asolve.
  - constructor.
  - constructor.
  - constructor.
    + apply H.
    + apply H0.
  - constructor.
    + apply H.
    + apply H0.
  - subst t'. eapply TMPAR_LamApp.
    + apply H.
    + apply H0.
    + unfold tm_tm_betared. asolve.
      apply ext_Tm. intros. destruct x; asolve.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
  - constructor. apply H0.
  - eapply TMPAR_ProdElimIntro.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - constructor. apply H0.
  - constructor.
    + apply H0.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
  - eapply TMPAR_SumElimIntro.
    + apply H0.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - constructor.
  - constructor.
  - constructor.
    + apply H.
    + apply H0.
  - constructor.
    + apply H.
    + apply H0.
  - constructor.
    + apply H.
    + apply H0.
  - subst S. eapply TYPAR_LamApp.
    + apply H.
    + apply H0.
    + unfold ty_tm_betared. asolve.
      apply ext_Ty. intros. destruct x; asolve.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
Qed.

Definition ren_tmpar := proj1 ren_par.

Definition ren_typar := proj2 ren_par.

Lemma ren_tyeq : forall T1 T2,
  T1 ===ty T2 ->
  forall xi_Tm,
  (ren_Ty xi_Tm T1) ===ty (ren_Ty xi_Tm T2).
Proof.
  intros T1 T2 H. induction H; intros; asolve.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply ren_typar; eassumption.
    + apply IHclos_refl_sym_trans_1n.
Qed.

Lemma ren_kipar : forall K K',
  K ==>ki K' ->
  forall xi_Tm, (ren_Ki xi_Tm K) ==>ki (ren_Ki xi_Tm K').
Proof.
  intros K K' H. induction H; intros xi_Tm.
  - unfold ren_Ki. simpl. apply KIPAR_Star.
  - rewrite ren_Ki_Pi. rewrite ren_Ki_Pi.
    apply KIPAR_Pi.
    + apply ren_typar. assumption.
    + apply IHki_par.
Qed.

Lemma ren_kieq : forall K J,
  K ===ki J ->
  forall xi_Tm, (ren_Ki xi_Tm K) ===ki (ren_Ki xi_Tm J).
Proof.
  intros K J H. induction H; intros xi_Tm.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply ren_kipar; eassumption.
    + apply IHclos_refl_sym_trans_1n.
Qed.

Lemma ren_ty_inj_subst : forall T i xi_Tm,
  ren_Ty (upRen_Tm_Tm xi_Tm) (ty_inj_subst T i) = ty_inj_subst (ren_Ty (upRen_Tm_Tm xi_Tm) T) i.
Proof.
  intros. unfold ty_inj_subst. asolve.
Qed.

Lemma ren_wf_kind_kinding_typing :
  (forall Gamma K,
   <[| Gamma |-- K |]> ->
   forall Gamma' xi_Tm,
   (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi_Tm x) = Some (ren_Ty xi_Tm S)) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' X = Some (ren_Ki xi_Tm J)) ->
   <[| Gamma' |-- {ren_Ki xi_Tm K} |]>)
  /\
  (forall Gamma T K,
   <[[ Gamma |-- T \in K ]]> ->
   forall Gamma' xi_Tm,
   (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi_Tm x) = Some (ren_Ty xi_Tm S)) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' X = Some (ren_Ki xi_Tm J)) ->
   <[[ Gamma' |-- {ren_Ty xi_Tm T} \in {ren_Ki xi_Tm K} ]]>)
  /\
  (forall Gamma t T,
   <[ Gamma |-- t \in T ]> ->
   forall Gamma' xi_Tm,
   (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi_Tm x) = Some (ren_Ty xi_Tm S)) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' X = Some (ren_Ki xi_Tm J)) ->
   <[ Gamma' |-- {ren_Tm xi_Tm t} \in {ren_Ty xi_Tm T} ]>).
Proof.
  apply wf_kind_kinding_typing_mutind2; intros.
  - unfold ren_Ki. simpl. apply WfK_Star.
  - subst GammaS. rewrite ren_Ki_Pi. eapply WfK_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H1.
      * apply tm_lookup_up_push. assumption.
      * apply ty_lookup_up_push. assumption.
  - apply K_Var. apply H1. assumption.
  - subst GammaS. eapply K_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push. assumption.
      * apply ty_lookup_up_push. assumption.
  - subst GammaS. rewrite ren_Ki_Pi. eapply K_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push. assumption.
      * apply ty_lookup_up_push. assumption.
  - subst K'.
    assert (HS' : <[[ Gamma' |-- {ren_Ty xi_Tm S} \in Pi {ren_Ty xi_Tm T}, {ren_Ki (upRen_Tm_Tm xi_Tm) K} ]]>).
    { rewrite <- ren_Ki_Pi. apply H; assumption. }
    cbn [ren_Ty]. eapply K_App.
    + eassumption.
    + apply H0; assumption.
    + unfold ki_tm_betared, ren_Ki. asolve. apply ext_Ki.
      intros. destruct x; try reflexivity.
      * symmetry. apply rinstInst'_Tm.
  - eapply K_Conv.
    + apply H0; assumption.
    + apply ren_kieq. assumption.
    + apply H1; assumption.
  - apply K_Prod.
    eapply Forall_map_l; try eassumption.
    intros x [_ IH]. apply IH; assumption.
  - apply K_Sum.
    eapply Forall_map_l; try eassumption.
    intros x [_ IH]. apply IH; assumption.
  - apply K_Unit.
  - apply T_Var. apply H0. assumption.
  - subst GammaS. eapply T_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H1.
      * apply tm_lookup_up_push. assumption.
      * apply ty_lookup_up_push. assumption.
  - subst S'. eapply T_App.
    + apply H; assumption.
    + apply H0; assumption.
    + change (ren_Ty xi_Tm (ty_tm_betared S t2)
        = ty_tm_betared (ren_Ty (upRen_Tm_Tm xi_Tm) S) (ren_Tm xi_Tm t2)).
      unfold ty_tm_betared. asolve.
  - eapply T_Conv.
    + apply H0; assumption.
    + apply ren_tyeq. assumption.
    + apply H1; assumption.
  - apply T_Tuple.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH; assumption.
  - eapply T_Proj.
    + apply H0; assumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - eapply T_Inj.
    + apply H0; assumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
    + apply H1; assumption.
  - subst GammaS S'. eapply T_Case.
    + simpl in H0. apply H0; assumption.
    + reflexivity.
    + eapply H1.
      * apply (tm_lookup_up_push _ _ _ <{{ Sum Ts }}>). assumption.
      * apply (ty_lookup_up_push _ _ _ <{{ Sum Ts }}>). assumption.
    + rewrite length_map. rewrite length_map. assumption.
    + intros i ti' Ti' Hti HTi.
      rewrite nth_error_map in Hti. rewrite nth_error_map in HTi.
      destruct (nth_error ts i) as [ti|] eqn:Hti'; inversion Hti.
      destruct (nth_error Ts i) as [Ti|] eqn:HTi'; inversion HTi.
      rewrite <- ren_ty_inj_subst. apply H2; assumption.
    + unfold ty_tm_betared. asolve.
  - apply T_Unit.
Qed.

Definition ren_wf_kind := proj1 ren_wf_kind_kinding_typing.

Definition ren_kinding := proj1 (proj2 ren_wf_kind_kinding_typing).

Definition ren_typing := proj2 (proj2 ren_wf_kind_kinding_typing).

Lemma weaken_tm_ren_kinding : forall Gamma T K S K',
  <[[ Gamma |-- T \in K ]]> ->
  K' = ren_Ki Datatypes.S K ->
  <[[ Gamma ,: S |-- {ren_Ty Datatypes.S T} \in K' ]]>.
Proof.
  intros Gamma T K S K' H HK. subst K'.
  eapply ren_kinding.
  - eassumption.
  - intros y T' Hy. simpl. rewrite tm_lookup_tmshift. rewrite Hy. reflexivity.
  - intros X J HX. simpl. rewrite ty_lookup_tmshift. rewrite HX. reflexivity.
Qed.

(* Substitution *)
Lemma subst_ty_tm_betared : forall T v sigma_Tm,
  subst_Ty sigma_Tm (ty_tm_betared T v) =
  ty_tm_betared (subst_Ty (up_Tm_Tm sigma_Tm) T) (subst_Tm sigma_Tm v).
Proof.
  intros. unfold ty_tm_betared. asolve.
  apply ext_Ty. intros [|n]; asolve.
Qed.

Lemma subst_ty_inj_subst : forall T i sigma_Tm,
  subst_Ty (up_Tm_Tm sigma_Tm) (ty_inj_subst T i) = ty_inj_subst (subst_Ty (up_Tm_Tm sigma_Tm) T) i.
Proof.
  intros. unfold ty_inj_subst. asolve.
  apply ext_Ty; intros [|n]; substify; asolve.
Qed.

Lemma subst_par :
  (forall t t',
   t ==>tm t' ->
   forall sigma_Tm,
   (subst_Tm sigma_Tm t) ==>tm (subst_Tm sigma_Tm t'))
  /\
  (forall T T',
   T ==>ty T' ->
   forall sigma_Tm,
   (subst_Ty sigma_Tm T) ==>ty (subst_Ty sigma_Tm T')).
Proof.
  apply tm_ty_par_mutind2; intros; asolve; try (constructor; auto; fail); try apply tmpar_refl.
  - subst t'. eapply TMPAR_LamApp.
    + apply H.
    + apply H0.
    + unfold tm_tm_betared. asolve.
      apply ext_Tm. intros [|n]; asolve.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
  - eapply TMPAR_ProdElimIntro.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - constructor.
    + apply H0.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
  - eapply TMPAR_SumElimIntro.
    + apply H0.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - subst S. eapply TYPAR_LamApp.
    + apply H.
    + apply H0.
    + apply subst_ty_tm_betared.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
Qed.

Definition subst_typar := proj2 subst_par.

Lemma subst_tyeq : forall T1 T2,
  T1 ===ty T2 ->
  forall sigma_Tm,
  (subst_Ty sigma_Tm T1) ===ty (subst_Ty sigma_Tm T2).
Proof.
  intros T1 T2 H. induction H as [T | T1 T2 T3 H H0 IH]; intros.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left|right]; apply subst_typar; eassumption.
    + apply IH.
Qed.

Lemma subst_kipar : forall K K',
  K ==>ki K' ->
  forall sigma_Tm, (subst_Ki sigma_Tm K) ==>ki (subst_Ki sigma_Tm K').
Proof.
  intros K K' H. induction H; intros sigma_Tm.
  - simpl. apply KIPAR_Star.
  - simpl. apply KIPAR_Pi.
    + apply subst_typar. assumption.
    + apply IHki_par.
Qed.

Lemma subst_kieq : forall K J,
  K ===ki J ->
  forall sigma_Tm, (subst_Ki sigma_Tm K) ===ki (subst_Ki sigma_Tm J).
Proof.
  intros K J H. induction H as [K | K1 K2 K3 H H0 IH]; intros sigma_Tm.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply subst_kipar; eassumption.
    + apply IH.
Qed.

Lemma tm_lookup_subst_push : forall Gamma Gamma' sigma_Tm T,
  (forall x S, tm_lookup Gamma x = Some S -> <[ Gamma' |-- {sigma_Tm x} \in {subst_Ty sigma_Tm S} ]>) ->
  forall x S,
    tm_lookup (Gamma ,: T) x = Some S ->
    <[ Gamma' ,: {subst_Ty sigma_Tm T} |-- {up_Tm_Tm sigma_Tm x} \in {subst_Ty (up_Tm_Tm sigma_Tm) S} ]>.
Proof.
  intros Gamma Gamma' sigma_Tm T Hsig x S Hx.
  destruct x as [|x'].
  - inversion Hx; subst. asolve. apply T_Var. asolve.
  - simpl in Hx. rewrite tm_lookup_tmshift in Hx.
    destruct (tm_lookup Gamma x') as [S1|] eqn:EqG; try discriminate.
    inversion Hx; subst.
    replace (subst_Ty (up_Tm_Tm sigma_Tm) (ren_Ty Datatypes.S S1)) with (ren_Ty Datatypes.S (subst_Ty sigma_Tm S1)) by asolve.
    simpl.
    eapply ren_typing.
    + apply Hsig. eassumption.
    + intros y T' Hy. simpl. rewrite tm_lookup_tmshift. rewrite Hy. reflexivity.
    + intros X K HX. simpl. rewrite ty_lookup_tmshift. rewrite HX. reflexivity.
Qed.

Lemma ty_lookup_subst_push : forall Gamma Gamma' sigma_Tm T,
  (forall X K, ty_lookup Gamma X = Some K -> ty_lookup Gamma' X = Some (subst_Ki sigma_Tm K)) ->
  forall X K,
    ty_lookup (Gamma ,: T) X = Some K ->
    ty_lookup (Gamma' ,: {subst_Ty sigma_Tm T}) X = Some (subst_Ki (up_Tm_Tm sigma_Tm) K).
Proof.
  intros Gamma Gamma' sigma_Tm T Hsig X K HX.
  simpl in HX. rewrite ty_lookup_tmshift in HX.
  destruct (ty_lookup Gamma X) as [K1|] eqn:EqG; try discriminate.
  inversion HX; subst.
  simpl. rewrite ty_lookup_tmshift. rewrite (Hsig X K1 EqG).
  simpl. f_equal. symmetry. unfold ren_Ki. asolve. apply ext_Ki. intros n. asolve. apply rinstInst'_Tm.
Qed.

Lemma subst_wf_kind_kinding_typing :
  (forall Gamma K,
   <[| Gamma |-- K |]> ->
   forall Gamma' sigma_Tm,
   (forall x S, tm_lookup Gamma x = Some S -> <[ Gamma' |-- {sigma_Tm x} \in {subst_Ty sigma_Tm S} ]>) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' X = Some (subst_Ki sigma_Tm J)) ->
   <[| Gamma' |-- {subst_Ki sigma_Tm K} |]>)
  /\
  (forall Gamma T K,
   <[[ Gamma |-- T \in K ]]> ->
   forall Gamma' sigma_Tm,
   (forall x S, tm_lookup Gamma x = Some S -> <[ Gamma' |-- {sigma_Tm x} \in {subst_Ty sigma_Tm S} ]>) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' X = Some (subst_Ki sigma_Tm J)) ->
   <[[ Gamma' |-- {subst_Ty sigma_Tm T} \in {subst_Ki sigma_Tm K} ]]>)
  /\
  (forall Gamma t T,
   <[ Gamma |-- t \in T ]> ->
   forall Gamma' sigma_Tm,
   (forall x S, tm_lookup Gamma x = Some S -> <[ Gamma' |-- {sigma_Tm x} \in {subst_Ty sigma_Tm S} ]>) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' X = Some (subst_Ki sigma_Tm J)) ->
   <[ Gamma' |-- {subst_Tm sigma_Tm t} \in {subst_Ty sigma_Tm T} ]>).
Proof.
  apply wf_kind_kinding_typing_mutind2; intros; simpl.
  - simpl. apply WfK_Star.
  - subst GammaS. simpl. eapply WfK_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H1.
      * apply tm_lookup_subst_push. assumption.
      * apply ty_lookup_subst_push. assumption.
  - apply K_Var. apply H1. assumption.
  - subst GammaS. eapply K_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push. assumption.
      * apply ty_lookup_subst_push. assumption.
  - subst GammaS. simpl. eapply K_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push. assumption.
      * apply ty_lookup_subst_push. assumption.
  - subst K'. eapply K_App.
    + apply H; assumption.
    + apply H0; assumption.
    + change (subst_Ki sigma_Tm (ki_tm_betared K t)
        = ki_tm_betared (subst_Ki (up_Tm_Tm sigma_Tm) K) (subst_Tm sigma_Tm t)).
      unfold ki_tm_betared. asolve.
      apply ext_Ki. intros [|n]; asolve.
  - eapply K_Conv.
    + apply H0; assumption.
    + apply subst_kieq. assumption.
    + apply H1; assumption.
  - apply K_Prod.
    eapply Forall_map_l; try eassumption.
    intros x [_ IH]. apply IH; assumption.
  - apply K_Sum.
    eapply Forall_map_l; try eassumption.
    intros x [_ IH]. apply IH; assumption.
  - apply K_Unit.
  - apply H0. assumption.
  - subst GammaS. eapply T_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H1.
      * apply tm_lookup_subst_push. assumption.
      * apply ty_lookup_subst_push. assumption.
  - subst S'. eapply T_App.
    + apply H; assumption.
    + apply H0; assumption.
    + apply subst_ty_tm_betared.
  - eapply T_Conv.
    + apply H0; assumption.
    + apply subst_tyeq. assumption.
    + apply H1; assumption.
  - apply T_Tuple.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH; assumption.
  - eapply T_Proj.
    + apply H0; assumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - eapply T_Inj.
    + apply H0; assumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
    + apply H1; assumption.
  - subst GammaS S'. eapply T_Case.
    + simpl in H0. apply H0; assumption.
    + reflexivity.
    + eapply H1.
      * apply (tm_lookup_subst_push _ _ _ <{{ Sum Ts }}>). assumption.
      * apply (ty_lookup_subst_push _ _ _ <{{ Sum Ts }}>). assumption.
    + rewrite length_map. rewrite length_map. assumption.
    + intros i ti' Ti' Hti HTi.
      rewrite nth_error_map in Hti. rewrite nth_error_map in HTi.
      destruct (nth_error ts i) as [ti|] eqn:Hti'; inversion Hti.
      destruct (nth_error Ts i) as [Ti|] eqn:HTi'; inversion HTi.
      rewrite <- subst_ty_inj_subst. apply H2; assumption.
    + apply subst_ty_tm_betared.
  - apply T_Unit.
Qed.

Definition subst_kinding := proj1 (proj2 subst_wf_kind_kinding_typing).

Definition subst_typing := proj2 (proj2 subst_wf_kind_kinding_typing).

(* Shifting type variables *)
Lemma tyshift_ren :
  (forall T xi_Tm, tyshift_Ty (ren_Ty xi_Tm T) = ren_Ty xi_Tm (tyshift_Ty T)) /\
  (forall t xi_Tm, tyshift_Tm (ren_Tm xi_Tm t) = ren_Tm xi_Tm (tyshift_Tm t)).
Proof.
  apply Ty_Tm_mutind2; intros; asolve; f_equal; auto;
  rewrite !map_map; apply map_ext_Forall;
  eapply Forall_impl; try eassumption; intros; auto.
Qed.

Definition tyshift_ren_Ty := proj1 tyshift_ren.

Definition tyshift_ren_Tm := proj2 tyshift_ren.

Lemma tyshift_up : forall sigma_Tm n,
  tyshift_Tm (up_Tm_Tm sigma_Tm n) = up_Tm_Tm (fun m => tyshift_Tm (sigma_Tm m)) n.
Proof.
  intros. destruct n; asolve. apply tyshift_ren_Tm.
Qed.

Lemma tyshift_subst :
  (forall T sigma_Tm,
     tyshift_Ty (subst_Ty sigma_Tm T) = subst_Ty (fun n => tyshift_Tm (sigma_Tm n)) (tyshift_Ty T)) /\
  (forall t sigma_Tm,
     tyshift_Tm (subst_Tm sigma_Tm t) = subst_Tm (fun n => tyshift_Tm (sigma_Tm n)) (tyshift_Tm t)).
Proof.
  apply Ty_Tm_mutind2; intros; asolve; f_equal; auto;
  try (rewrite !map_map; apply map_ext_Forall;
       eapply Forall_impl; try eassumption; intros; auto; fail).
  - rewrite H0. apply ext_Ty. apply tyshift_up.
  - rewrite H0. apply ext_Ty. apply tyshift_up.
  - rewrite H0. apply ext_Tm. apply tyshift_up.
Qed.

Definition tyshift_subst_Ty := proj1 tyshift_subst.

Definition tyshift_subst_Tm := proj2 tyshift_subst.

Lemma tyshift_subst_Ki : forall K sigma_Tm,
  tyshift_Ki (subst_Ki sigma_Tm K) = subst_Ki (fun n => tyshift_Tm (sigma_Tm n)) (tyshift_Ki K).
Proof.
  intros K. induction K as [|T K IH]; intros sigma_Tm; simpl.
  - reflexivity.
  - rewrite tyshift_subst_Ty. rewrite IH. f_equal. apply ext_Ki. apply tyshift_up.
Qed.

Lemma tyshift_ty_inj_subst : forall T i,
  tyshift_Ty (ty_inj_subst T i) = ty_inj_subst (tyshift_Ty T) i.
Proof.
  intros. unfold ty_inj_subst. rewrite tyshift_subst_Ty.
  apply ext_Ty. intros [|n]; asolve.
Qed.

Lemma tyshift_par :
  (forall t t',
   t ==>tm t' ->
   (tyshift_Tm t) ==>tm (tyshift_Tm t'))
  /\
  (forall T T',
   T ==>ty T' ->
   (tyshift_Ty T) ==>ty (tyshift_Ty T')).
Proof.
  apply tm_ty_par_mutind2; intros; asolve; try (constructor; auto; fail).
  - subst t'. eapply TMPAR_LamApp.
    + apply H.
    + apply H0.
    + unfold tm_tm_betared. rewrite tyshift_subst_Tm.
      apply ext_Tm. intros [|n]; asolve.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
  - eapply TMPAR_ProdElimIntro.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - constructor.
    + apply H0.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
  - eapply TMPAR_SumElimIntro.
    + apply H0.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - subst S. eapply TYPAR_LamApp.
    + apply H.
    + apply H0.
    + unfold ty_tm_betared. rewrite tyshift_subst_Ty.
      apply ext_Ty. intros [|n]; asolve.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
Qed.

Definition tyshift_tmpar := proj1 tyshift_par.

Definition tyshift_typar := proj2 tyshift_par.

Lemma tyshift_tyeq : forall T1 T2,
  T1 ===ty T2 ->
  (tyshift_Ty T1) ===ty (tyshift_Ty T2).
Proof.
  intros T1 T2 H. induction H as [T | T1 T2 T3 H H0 IH]; intros.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply tyshift_typar; eassumption.
    + apply IH.
Qed.

Lemma tyshift_kipar : forall K K',
  K ==>ki K' ->
  tyshift_Ki K ==>ki tyshift_Ki K'.
Proof.
  intros K K' H. induction H; simpl.
  - apply KIPAR_Star.
  - apply KIPAR_Pi.
    + apply tyshift_typar. assumption.
    + apply IHki_par.
Qed.

Lemma tyshift_kieq : forall K J,
  K ===ki J ->
  tyshift_Ki K ===ki tyshift_Ki J.
Proof.
  intros K J H. induction H as [T | T1 T2 T3 H H0 IH].
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply tyshift_kipar; eassumption.
    + apply IH.
Qed.

Lemma tm_lookup_tyshift_push : forall Gamma Gamma' T,
  (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' x = Some (tyshift_Ty S)) ->
  forall x S,
    tm_lookup (Gamma ,: T) x = Some S ->
    tm_lookup (Gamma' ,: {tyshift_Ty T}) x = Some (tyshift_Ty S).
Proof.
  intros Gamma Gamma' T Hsh x S Hx.
  destruct x as [|x'].
  - inversion Hx; subst. asolve. rewrite tyshift_ren_Ty. reflexivity.
  - simpl in Hx. rewrite tm_lookup_tmshift in Hx.
    destruct (tm_lookup Gamma x') as [S1|] eqn:EqG; try discriminate.
    inversion Hx. simpl. rewrite tm_lookup_tmshift.
    rewrite (Hsh x' S1 EqG). rewrite tyshift_ren_Ty. reflexivity.
Qed.

Lemma ty_lookup_tyshift_push : forall Gamma Gamma' T,
  (forall X K, ty_lookup Gamma X = Some K -> ty_lookup Gamma' (Datatypes.S X) = Some (tyshift_Ki K)) ->
  forall X K,
    ty_lookup (Gamma ,: T) X = Some K ->
    ty_lookup (Gamma' ,: {tyshift_Ty T}) (Datatypes.S X) = Some (tyshift_Ki K).
Proof.
  intros Gamma Gamma' T Hsh X K HX.
  simpl in HX. rewrite ty_lookup_tmshift in HX.
  destruct (ty_lookup Gamma X) as [K1|] eqn:EqG; try discriminate.
  inversion HX; subst.
  simpl. rewrite ty_lookup_tmshift. rewrite (Hsh X K1 EqG).
  unfold ren_Ki. rewrite tyshift_subst_Ki. reflexivity.
Qed.

Lemma tyshift_wf_kind_kinding_typing :
  (forall Gamma K,
   <[| Gamma |-- K |]> ->
   forall Gamma',
   (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' x = Some (tyshift_Ty S)) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' (Datatypes.S X) = Some (tyshift_Ki J)) ->
   <[| Gamma' |-- {tyshift_Ki K} |]>)
  /\
  (forall Gamma T K,
   <[[ Gamma |-- T \in K ]]> ->
   forall Gamma',
   (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' x = Some (tyshift_Ty S)) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' (Datatypes.S X) = Some (tyshift_Ki J)) ->
   <[[ Gamma' |-- {tyshift_Ty T} \in {tyshift_Ki K} ]]>)
  /\
  (forall Gamma t T,
   <[ Gamma |-- t \in T ]> ->
   forall Gamma',
   (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' x = Some (tyshift_Ty S)) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' (Datatypes.S X) = Some (tyshift_Ki J)) ->
   <[ Gamma' |-- {tyshift_Tm t} \in {tyshift_Ty T} ]>).
Proof.
  apply wf_kind_kinding_typing_mutind2; intros; simpl.
  - apply WfK_Star.
  - subst GammaS. eapply WfK_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H1.
      * apply tm_lookup_tyshift_push. assumption.
      * apply ty_lookup_tyshift_push. assumption.
  - apply K_Var. apply H1. assumption.
  - subst GammaS. eapply K_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_tyshift_push. assumption.
      * apply ty_lookup_tyshift_push. assumption.
  - subst GammaS. eapply K_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_tyshift_push. assumption.
      * apply ty_lookup_tyshift_push. assumption.
  - subst K'. eapply K_App.
    + apply H; assumption.
    + apply H0; assumption.
    + unfold ki_tm_betared. rewrite tyshift_subst_Ki.
      apply ext_Ki. intros [|n]; asolve.
  - eapply K_Conv.
    + apply H0; assumption.
    + apply tyshift_kieq. assumption.
    + apply H1; assumption.
  - apply K_Prod.
    eapply Forall_map_l; try eassumption.
    intros x [_ IH]. apply IH; assumption.
  - apply K_Sum.
    eapply Forall_map_l; try eassumption.
    intros x [_ IH]. apply IH; assumption.
  - apply K_Unit.
  - apply T_Var. apply H0. assumption.
  - subst GammaS. eapply T_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H1.
      * apply tm_lookup_tyshift_push. assumption.
      * apply ty_lookup_tyshift_push. assumption.
  - subst S'. eapply T_App.
    + apply H; assumption.
    + apply H0; assumption.
    + unfold ty_tm_betared. rewrite tyshift_subst_Ty.
      apply ext_Ty. intros [|n]; asolve.
  - eapply T_Conv.
    + apply H0; assumption.
    + apply tyshift_tyeq. assumption.
    + apply H1; assumption.
  - apply T_Tuple.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH; assumption.
  - eapply T_Proj.
    + apply H0; assumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - eapply T_Inj.
    + apply H0; assumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
    + apply H1; assumption.
  - subst GammaS S'. eapply T_Case.
    + simpl in H0. apply H0; assumption.
    + reflexivity.
    + apply H1.
      * apply (tm_lookup_tyshift_push _ _ <{{ Sum Ts }}>). assumption.
      * apply (ty_lookup_tyshift_push _ _ <{{ Sum Ts }}>). assumption.
    + rewrite length_map. rewrite length_map. assumption.
    + intros i ti' Ti' Hti HTi.
      rewrite nth_error_map in Hti. rewrite nth_error_map in HTi.
      destruct (nth_error ts i) as [ti|] eqn:Hti'; inversion Hti.
      destruct (nth_error Ts i) as [Ti|] eqn:HTi'; inversion HTi.
      rewrite <- tyshift_ty_inj_subst. apply H2; assumption.
    + unfold ty_tm_betared. rewrite tyshift_subst_Ty.
      apply ext_Ty. intros [|n]; asolve.
  - apply T_Unit.
Qed.

Definition tyshift_wf_kind := proj1 tyshift_wf_kind_kinding_typing.

Definition tyshift_kinding := proj1 (proj2 tyshift_wf_kind_kinding_typing).

Definition tyshift_typing := proj2 (proj2 tyshift_wf_kind_kinding_typing).

Lemma tm_lookup_tyshift : forall Gamma x,
  tm_lookup (map tyshift_decl Gamma) x = option_map tyshift_Ty (tm_lookup Gamma x).
Proof.
  intros Gamma. induction Gamma as [|[K|T] Gamma' IH]; intros [|x]; asolve.
Qed.

Lemma ty_lookup_tyshift : forall Gamma X,
  ty_lookup (map tyshift_decl Gamma) X = option_map tyshift_Ki (ty_lookup Gamma X).
Proof.
  intros Gamma. induction Gamma as [|[K|T] Gamma' IH]; intros [|x]; asolve.
Qed.

(* Regularity *)
Lemma wf_ctx_tm_lookup : forall Gamma,
  wf_ctx Gamma ->
  forall x T, tm_lookup Gamma x = Some T -> <[[ Gamma |-- T \in * ]]>.
Proof.
  intros Gamma H. induction H; intros x U Hx.
  - discriminate Hx.
  - simpl in Hx. rewrite tm_lookup_tyshift in Hx.
    destruct (tm_lookup Gamma x) as [S1|] eqn:EqG; try discriminate.
    inversion Hx; subst.
    change <{| * |}> with (tyshift_Ki KiStar).
    eapply tyshift_kinding.
    + eapply IHwf_ctx. eassumption.
    + intros y S2 Hy. simpl. rewrite tm_lookup_tyshift. rewrite Hy. reflexivity.
    + intros X J HX. simpl. rewrite ty_lookup_tyshift. rewrite HX. reflexivity.
  - destruct x as [|x'].
    + inversion Hx; subst.
      eapply weaken_tm_ren_kinding.
      * eassumption.
      * reflexivity.
    + simpl in Hx. rewrite tm_lookup_tmshift in Hx.
      destruct (tm_lookup Gamma x') as [S1|] eqn:EqG; try discriminate.
      inversion Hx; subst.
      eapply weaken_tm_ren_kinding.
      * eapply IHwf_ctx. eassumption.
      * reflexivity.
Qed.

Lemma kinding_pi_form : forall Gamma T S K,
  <[[ Gamma |-- ||:T, S \in K ]]> ->
  <[[ Gamma |-- T \in * ]]> /\
  <[[ Gamma ,: T |-- S \in * ]]>.
Proof.
  intros Gamma T S K H.
  remember <{{ ||:T,S }}> as Ty0.
  generalize dependent HeqTy0.
  induction H; try discriminate; intros.
  - inversion HeqTy0; subst. split; assumption.
  - apply IHkinding. assumption.
Qed.

Lemma kinding_prod_form : forall Gamma Ts K,
  <[[ Gamma |-- Prod Ts \in K ]]> ->
  Forall (fun T => <[[ Gamma |-- T \in * ]]>) Ts.
Proof.
  intros Gamma Ts K H.
  remember <{{ Prod Ts }}> as Ty0.
  generalize dependent HeqTy0.
  induction H; try discriminate; intros.
  - apply IHkinding. assumption.
  - inversion HeqTy0; subst. assumption.
Qed.

Lemma kinding_sum_form : forall Gamma Ts K,
  <[[ Gamma |-- Sum Ts \in K ]]> ->
  Forall (fun T => <[[ Gamma |-- T \in * ]]>) Ts.
Proof.
  intros Gamma Ts K H.
  remember <{{ Sum Ts }}> as Ty0.
  generalize dependent HeqTy0.
  induction H; try discriminate; intros.
  - apply IHkinding. assumption.
  - inversion HeqTy0; subst. assumption.
Qed.

Lemma pop_lookup : forall Gamma T' v,
  <[ Gamma |-- v \in T' ]> ->
  (forall x S, tm_lookup (Gamma ,: T') x = Some S ->
   <[ Gamma |-- {scons v TmVar x} \in {subst_Ty (scons v TmVar) S} ]>) /\
  (forall X K, ty_lookup (Gamma ,: T') X = Some K ->
   ty_lookup Gamma X = Some (subst_Ki (scons v TmVar) K)).
Proof.
  intros Gamma T' v Hv. split.
  - intros [|x] S H.
    + inversion H. asolve.
    + simpl in H. rewrite tm_lookup_tmshift in H.
      destruct (tm_lookup Gamma x) eqn:E; inversion H. asolve. apply T_Var. assumption.
  - intros X K H. simpl in H. rewrite ty_lookup_tmshift in H.
    destruct (ty_lookup Gamma X); inversion H. unfold ren_Ki. asolve. asolve.
Qed.

Lemma pop_subst_kinding : forall T' Gamma S v,
  <[[ Gamma ,: T' |-- S \in * ]]> ->
  <[ Gamma |-- v \in T' ]> ->
  <[[ Gamma |-- {ty_tm_betared S v} \in * ]]>.
Proof.
  intros. apply pop_lookup in H0 as [H1 H2].
  unfold ty_tm_betared. change <{| * |}> with (subst_Ki (scons v TmVar) KiStar).
  eapply subst_kinding; eassumption.
Qed.

Lemma pop_subst_typing : forall T' Gamma t S v,
  <[ Gamma ,: T' |-- t \in S ]> ->
  <[ Gamma |-- v \in T' ]> ->
  <[ Gamma |-- {tm_tm_betared t v} \in {ty_tm_betared S v} ]>.
Proof.
  intros. apply pop_lookup in H0 as [H1 H2].
  unfold tm_tm_betared, ty_tm_betared.
  eapply subst_typing; eassumption.
Qed.

Lemma regularity :
  forall Gamma t T,
  <[ Gamma |-- t \in T ]> ->
  wf_ctx Gamma ->
  <[[ Gamma |-- T \in * ]]>.
Proof.
  intros Gamma t T H.
  induction H using typing_ind2; intros HW.
  - eapply wf_ctx_tm_lookup; eassumption.
  - subst GammaS. eapply K_Pi.
    + assumption.
    + reflexivity.
    + apply IHtyping. apply WfC_Tm; assumption.
  - pose proof (IHtyping1 HW) as HK.
    apply kinding_pi_form in HK as [HKT HKS].
    subst S'. eapply pop_subst_kinding; eassumption.
  - assumption.
  - apply K_Prod.
    eapply Forall2_Forall_r; try eassumption.
    intros x y [_ IH]. apply IH. assumption.
  - pose proof (IHtyping HW) as HK.
    apply kinding_prod_form in HK.
    eapply Forall_nth_error in HK; eassumption.
  - assumption.
  - subst GammaS S'. eapply pop_subst_kinding; eassumption.
  - apply K_Unit.
Qed.

(* Confluence *)
Lemma up_tmpar : forall sigma_Tm sigma_Tm',
  (forall n, (sigma_Tm n) ==>tm (sigma_Tm' n)) ->
  forall n, (up_Tm_Tm sigma_Tm n) ==>tm (up_Tm_Tm sigma_Tm' n).
Proof.
  intros. destruct n.
  - constructor.
  - apply ren_tmpar. apply H.
Qed.

Lemma subst_tmpar_lemma :
  (forall t t',
   t ==>tm t' ->
   forall sigma_Tm sigma_Tm',
   (forall n, (sigma_Tm n) ==>tm (sigma_Tm' n)) ->
   subst_Tm sigma_Tm t ==>tm subst_Tm sigma_Tm' t')
  /\
  (forall T T',
   T ==>ty T' ->
   forall sigma_Tm sigma_Tm',
   (forall n, (sigma_Tm n) ==>tm (sigma_Tm' n)) ->
   subst_Ty sigma_Tm T ==>ty subst_Ty sigma_Tm' T').
Proof.
  apply tm_ty_par_mutind2; intros; asolve.
  - constructor.
  - constructor.
    + apply H. assumption.
    + apply H0. apply up_tmpar. assumption.
  - constructor.
    + apply H. assumption.
    + apply H0. assumption.
  - eapply TMPAR_LamApp.
    + apply H. apply up_tmpar. eassumption.
    + apply H0. apply H3.
    + subst t'. unfold tm_tm_betared. asolve.
      apply ext_Tm. intros [|n]; asolve.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH. assumption.
  - constructor. apply H0. assumption.
  - eapply TMPAR_ProdElimIntro.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH. eassumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - constructor. apply H0. assumption.
  - constructor.
    + apply H0. assumption.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH. assumption.
  - eapply TMPAR_SumElimIntro.
    + apply H0. assumption.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH. eassumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - constructor.
  - constructor.
  - constructor.
    + apply H. assumption.
    + apply H0. apply up_tmpar. assumption.
  - constructor.
    + apply H. assumption.
    + apply H0. apply up_tmpar. assumption.
  - constructor.
    + apply H. assumption.
    + apply H0. assumption.
  - eapply TYPAR_LamApp.
    + apply H. apply up_tmpar. eassumption.
    + apply H0. apply H3.
    + subst S. apply subst_ty_tm_betared.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH. assumption.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH. assumption.
Qed.

Definition tmsubst_tmpar_lemma := proj1 subst_tmpar_lemma.

Definition tysubst_tmpar_lemma := proj2 subst_tmpar_lemma.

Lemma tmtmbetared_tmpar_lemma :
  forall t1 t2 t1' t2',
    (t1 ==>tm t1') ->
    (t2 ==>tm t2') ->
    tm_tm_betared t1 t2 ==>tm tm_tm_betared t1' t2'.
Proof.
  intros. apply tmsubst_tmpar_lemma.
  - assumption.
  - intros. destruct n; simpl.
    + assumption.
    + constructor.
Qed.

Lemma tytmbetared_typar_lemma :
  forall T1 T1' t2 t2',
    (T1 ==>ty T1') ->
    (t2 ==>tm t2') ->
    ty_tm_betared T1 t2 ==>ty ty_tm_betared T1' t2'.
Proof.
  intros. apply tysubst_tmpar_lemma.
  - assumption.
  - intros. destruct n; simpl.
    + assumption.
    + constructor.
Qed.

Lemma tmpar_tuple_inv : forall ts t',
  <{ tuple ts }> ==>tm t' ->
  exists ts', t' = <{ tuple ts' }> /\ Forall2 tm_par ts ts'.
Proof.
  intros. inversion H; subst. exists ts'. split.
  - reflexivity.
  - assumption.
Qed.

Lemma tmpar_inj_inv : forall i t1 t',
  <{ inj i t1 }> ==>tm t' ->
  exists t1', t' = <{ inj i t1' }> /\ (t1 ==>tm t1').
Proof.
  intros. inversion H; subst. exists t1'. split.
  - reflexivity.
  - assumption.
Qed.

Lemma tmpar_Forall2_diamond : forall ts ts' us,
  Forall2 (fun t t' => (t ==>tm t') /\
    (forall t3, t ==>tm t3 -> exists t4, (t' ==>tm t4) /\ (t3 ==>tm t4))) ts ts' ->
  Forall2 tm_par ts us ->
  exists ws, Forall2 tm_par ts' ws /\ Forall2 tm_par us ws.
Proof.
  intros. eapply Forall2_confluence.
  - eassumption.
  - eassumption.
  - intros x y z [_ IH] Hz. apply IH. assumption.
Qed.

Lemma typar_Forall2_diamond : forall Ts Ts' Us,
  Forall2 (fun T T' => (T ==>ty T') /\
    (forall T3, T ==>ty T3 -> exists T4, (T' ==>ty T4) /\ (T3 ==>ty T4))) Ts Ts' ->
  Forall2 ty_par Ts Us ->
  exists Ws, Forall2 ty_par Ts' Ws /\ Forall2 ty_par Us Ws.
Proof.
  intros. eapply Forall2_confluence.
  - eassumption.
  - eassumption.
  - intros x y z [_ IH] Hz. apply IH. assumption.
Qed.

Lemma confluence_single :
  (forall t1 t2,
   t1 ==>tm t2 ->
   forall t3, t1 ==>tm t3 ->
   exists t4, (t2 ==>tm t4) /\ (t3 ==>tm t4))
  /\
  (forall T1 T2,
   T1 ==>ty T2 ->
   forall T3, T1 ==>ty T3 ->
   exists T4, (T2 ==>ty T4) /\ (T3 ==>ty T4)).
Proof.
  apply tm_ty_par_mutind2.
  - intros. inversion H.
    exists <{ x }>. split; constructor.
  - intros. inversion H.
    exists <{ unit }>. split; constructor.
  - intros T1 T1' t2 t2' HT IHT Ht IHt t3 HU.
    inversion HU; subst.
    apply IHT in H1 as [VT [IHT1 IHT2] ].
    apply IHt in H3 as [Vt [IHt1 IHt2] ].
    exists <{ \:VT, Vt }>. split; constructor; assumption.
  - intros t1 t1' t2 t2' Ht1 IHt1 Ht2 IHt2 t3 HU.
    inversion HU; subst.
    + apply IHt1 in H1 as [V1 [IH11 IH12] ].
      apply IHt2 in H3 as [V2 [IH21 IH22] ].
      exists <{ V1 V2 }>. split; constructor; assumption.
    + inversion Ht1. subst.
      assert (HT1' : <{ \:T, t0 }> ==>tm <{ \:T, t1'0 }>).
      { constructor.
        - apply typar_refl.
        - assumption. }
      apply IHt1 in HT1' as [V1 [IH11 IH12] ].
      apply IHt2 in H2 as [V2 [IH21 IH22] ].
      inversion IH11. subst V1. inversion IH12. subst.
      exists (tm_tm_betared t2'2 V2). split.
      * eapply TMPAR_LamApp; try reflexivity; assumption.
      * apply tmtmbetared_tmpar_lemma; assumption.
  - intros T t1 t1' t2 t2' t' Ht1 IHt1 Ht2 IHt2 Heq t3 HU.
    subst t'. inversion HU; subst.
    + inversion H1; subst.
      apply IHt1 in H5 as [V1 [IH11 IH12] ].
      apply IHt2 in H3 as [V2 [IH21 IH22] ].
      exists (tm_tm_betared V1 V2). split.
      * apply tmtmbetared_tmpar_lemma; assumption.
      * eapply TMPAR_LamApp; try reflexivity; assumption.
    + apply IHt1 in H2 as [V1 [IH11 IH12] ].
      apply IHt2 in H4 as [V2 [IH21 IH22] ].
      exists (tm_tm_betared V1 V2). split;
      apply tmtmbetared_tmpar_lemma; assumption.
  - intros ts ts' HF t3 HU.
    inversion HU; subst.
    destruct (tmpar_Forall2_diamond _ _ _ HF H0) as [ws [Hws1 Hws2] ].
    exists <{ tuple ws }>. split; constructor; assumption.
  - intros i t1 t1' Ht IHt t3 HU.
    inversion HU; subst.
    + apply IHt in H2 as [V [IH1 IH2] ].
      exists <{ proj i V }>. split; apply TMPAR_ProdElim; assumption.
    + apply tmpar_tuple_inv in Ht as [us [Heq Hus] ]. subst t1'.
      assert (HT : <{ tuple ts }> ==>tm <{ tuple ts' }>).
      { constructor. assumption. }
      apply IHt in HT as [V [IH1 IH2] ].
      apply tmpar_tuple_inv in IH2 as [ws [Heq Hws] ]. subst V.
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Hws H3) as [w [Hw1 Hw2] ].
      exists w. split.
      * inversion IH1; subst. eapply TMPAR_ProdElimIntro; eassumption.
      * assumption.
  - intros i ts ts' t' HF Hnth t3 HU.
    inversion HU; subst.
    + apply tmpar_tuple_inv in H2 as [us [Heq Hus] ]. subst t1'.
      destruct (tmpar_Forall2_diamond _ _ _ HF Hus) as [ws [Hws1 Hws2] ].
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Hws1 Hnth) as [w [Hw1 Hw2] ].
      exists w. split.
      * assumption.
      * eapply TMPAR_ProdElimIntro; eassumption.
    + destruct (tmpar_Forall2_diamond _ _ _ HF H1) as [ws [Hws1 Hws2] ].
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Hws1 Hnth) as [w [Hw1 Hw2] ].
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Hws2 H3) as [w' [Hw1' Hw2'] ].
      rewrite Hw1 in Hw1'. inversion Hw1'. subst w'.
      exists w. split; assumption.
  - intros i t1 t1' Ht IHt t3 HU.
    inversion HU; subst.
    apply IHt in H2 as [V [IH1 IH2] ].
    exists <{ inj i V }>. split; constructor; assumption.
  - intros t t' ts ts' Ht IHt HF t3 HU.
    inversion HU; subst.
    + apply IHt in H1 as [V [IH1 IH2] ].
      destruct (tmpar_Forall2_diamond _ _ _ HF H3) as [ws [Hws1 Hws2] ].
      exists <{ case V of ws }>. split; apply TMPAR_SumElim; assumption.
    + apply tmpar_inj_inv in Ht as [u [Heq Hu] ]. subst t'.
      assert (HT : <{ inj i t0 }> ==>tm <{ inj i t'0 }>).
      { constructor. assumption. }
      apply IHt in HT as [V [IH1 IH2] ].
      apply tmpar_inj_inv in IH2 as [w [Heq Hw] ]. subst V.
      destruct (tmpar_Forall2_diamond _ _ _ HF H2) as [ws [Hws1 Hws2] ].
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Hws2 H4) as [s [Hs1 Hs2] ].
      exists <{ s w }>. split.
      * inversion IH1; subst. eapply TMPAR_SumElimIntro; eassumption.
      * apply TMPAR_App; assumption.
  - intros i t t' ts ts' ti' Ht IHt HF Hnth t3 HU.
    inversion HU; subst.
    + apply tmpar_inj_inv in H1 as [u [Heq Hu] ]. subst t'0.
      apply IHt in Hu as [W [IH1 IH2] ].
      destruct (tmpar_Forall2_diamond _ _ _ HF H3) as [ws [Hws1 Hws2] ].
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Hws1 Hnth) as [s [Hs1 Hs2] ].
      exists <{ s W }>. split.
      * apply TMPAR_App; assumption.
      * eapply TMPAR_SumElimIntro; eassumption.
    + apply IHt in H2 as [W [IH1 IH2] ].
      destruct (tmpar_Forall2_diamond _ _ _ HF H4) as [ws [Hws1 Hws2] ].
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Hws1 Hnth) as [s [Hs1 Hs2] ].
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Hws2 H5) as [s' [Hs1' Hs2'] ].
      rewrite Hs1 in Hs1'. inversion Hs1'. subst s'.
      exists <{ s W }>. split; apply TMPAR_App; assumption.
  - intros. inversion H.
    exists <{{ X }}>. split; constructor.
  - intros. inversion H.
    exists <{{ Unit }}>. split; constructor.
  - intros T1 T2 T1' T2' HT1 IHT1 HT2 IHT2 T3 HU.
    inversion HU; subst.
    apply IHT1 in H1 as [V1 [IH11 IH12] ].
    apply IHT2 in H3 as [V2 [IH21 IH22] ].
    exists <{{ ||:V1, V2 }}>. split; constructor; assumption.
  - intros T1 T2 T1' T2' HT1 IHT1 HT2 IHT2 T3 HU.
    inversion HU; subst.
    apply IHT1 in H1 as [V1 [IH11 IH12] ].
    apply IHT2 in H3 as [V2 [IH21 IH22] ].
    exists <{{ \:V1, V2 }}>. split; constructor; assumption.
  - intros T1 T1' t2 t2' HT IHT Ht IHt T3 HU.
    inversion HU; subst.
    + apply IHT in H1 as [VT [IHT1 IHT2] ].
      apply IHt in H3 as [Vt [IHt1 IHt2] ].
      exists <{{ VT Vt }}>. split; constructor; assumption.
    + assert (HT1' : <{{ \:T, T0 }}> ==>ty <{{ \:T, T1'0 }}>).
      { constructor.
        - apply typar_refl.
        - assumption. }
      apply IHT in HT1' as [V1 [IH11 IH12] ].
      inversion HT; subst.
      inversion IH11; subst.
      inversion IH12; subst.
      apply IHt in H2 as [Vt [IHt1 IHt2] ].
      exists (ty_tm_betared T2'0 Vt). split.
      * eapply TYPAR_LamApp; [eassumption | eassumption | reflexivity].
      * apply tytmbetared_typar_lemma; assumption.
  - intros T T1 T1' t2 t2' S HT IHT Ht IHt Heq T3 HU.
    subst S. inversion HU; subst.
    + inversion H1; subst.
      apply IHT in H5 as [V1 [IH11 IH12] ].
      apply IHt in H3 as [Vt [IHt1 IHt2] ].
      exists (ty_tm_betared V1 Vt). split.
      * apply tytmbetared_typar_lemma; assumption.
      * eapply TYPAR_LamApp; [eassumption | eassumption | reflexivity].
    + apply IHT in H2 as [V1 [IH11 IH12] ].
      apply IHt in H4 as [Vt [IHt1 IHt2] ].
      exists (ty_tm_betared V1 Vt). split;
      apply tytmbetared_typar_lemma; assumption.
  - intros Ts Ts' HF T3 HU.
    inversion HU; subst.
    destruct (typar_Forall2_diamond _ _ _ HF H0) as [Ws [HWs1 HWs2] ].
    exists <{{ Prod Ws }}>. split; constructor; assumption.
  - intros Ts Ts' HF T3 HU.
    inversion HU; subst.
    destruct (typar_Forall2_diamond _ _ _ HF H0) as [Ws [HWs1 HWs2] ].
    exists <{{ Sum Ws }}>. split; constructor; assumption.
Qed.

Lemma confluence_multi_single_ty :
  forall T1 T2 T3,
  (T1 ==>*ty T2) /\ (T1 ==>ty T3) ->
  exists T4, (T2 ==>ty T4) /\ (T3 ==>*ty T4).
Proof.
  intros. destruct H as [HT HU].
  generalize dependent T3. induction HT as [T1 | T1 T2 T3 H HT IHHT]; intros Tf HU.
  - exists Tf. split.
    + assumption.
    + constructor.
  - destruct (proj2 confluence_single T1 T2 H Tf HU) as [V' [HV'1 HV'2] ].
    apply IHHT in HV'1 as [V0 [HV'11 HV'12 ] ].
    exists V0. split.
    + assumption.
    + econstructor; eassumption.
Qed.

Lemma tyeq_implies_confluence :
  forall T1 T2,
    (T1 ===ty T2) ->
    exists T3, (T1 ==>*ty T3) /\ (T2 ==>*ty T3).
Proof.
  intros. induction H as [T | T1 T2 T3 H H0 IH].
  - exists T. split; constructor.
  - destruct IH as [U' [IH2 IH3] ].
    destruct H.
    + exists U'. split.
      * econstructor; eassumption.
      * assumption.
    + assert (exists V, (U' ==>ty V) /\ (T1 ==>*ty V)).
      * eapply confluence_multi_single_ty. split; [apply IH2 | assumption].
      * destruct H1 as [V [HU HT3] ]. exists V. split; try assumption.
        eapply typar_append. split; eassumption.
Qed.

(* Inversion *)
Lemma typar_preserves_form_pi :
  forall T1 T2 T,
  <{{ ||:T1,T2 }}> ==>*ty T ->
  exists T1' T2',
  T = <{{ ||:T1',T2' }}> /\ (T1 ==>*ty T1') /\ (T2 ==>*ty T2').
Proof.
  intros. remember <{{ ||:T1,T2 }}> as S.
  generalize dependent HeqS. generalize dependent T2. generalize dependent T1.
  induction H; intros.
  - exists T1, T2; repeat split; try assumption; apply rt1n_refl.
  - rewrite HeqS in H. inversion H; subst.
    edestruct IHclos_refl_trans_1n as [T1'' [T2'' [HT3 [HT1 HT2] ] ] ].
    + reflexivity.
    + exists T1'', T2''. repeat split.
      * assumption.
      * econstructor; eassumption.
      * econstructor; eassumption.
Qed.

Lemma invert_tyeq_pi :
  forall T1 S1 T2 S2,
  <{{ ||:T1,S1 }}> ===ty <{{ ||:T2,S2 }}> ->
  (T1 ===ty T2) /\ (S1 ===ty S2).
Proof.
  intros. apply tyeq_implies_confluence in H as [U [H1 H2] ].
  apply typar_preserves_form_pi in H1 as [UT [US [HU [H11 H12] ] ] ].
  apply typar_preserves_form_pi in H2 as [VT [VS [HV [H21 H22] ] ] ].
  subst U. inversion HV. subst VT VS. clear HV. split;
  eapply clos_rst1n_trans; [ | apply clos_rst1n_sym | | apply clos_rst1n_sym ];
  apply clos_rst_rst1n, clos_rt_clos_rst, clos_rt1n_rt; eassumption.
Qed.

Lemma context_conv_cons_kinding : forall Gamma T S S' K,
  <[[ Gamma |-- S \in * ]]> ->
  S ===ty S' ->
  <[[ Gamma ,: S |-- T \in K ]]> ->
  <[[ Gamma ,: S' |-- T \in K ]]>.
Proof.
  intros.
  replace T with (subst_Ty (fun n => TmVar n) T);
  try (rewrite <- instId'_Ty; reflexivity).
  replace K with (subst_Ki (fun n => TmVar n) K);
  try (rewrite <- instId'_Ki; reflexivity).
  eapply subst_kinding.
  - eassumption.
  - intros x S0 Hx. rewrite instId'_Ty.
    destruct x as [|x'].
    + inversion Hx; subst.
      eapply T_Conv.
      * apply T_Var. reflexivity.
      * apply ren_tyeq. apply clos_rst1n_sym. assumption.
      * eapply weaken_tm_ren_kinding.
        { eassumption. }
        { reflexivity. }
    + apply T_Var. simpl in *. rewrite tm_lookup_tmshift in *. assumption.
  - intros X J HX. rewrite instId'_Ki.
    simpl in *. rewrite ty_lookup_tmshift in *. assumption.
Qed.

Lemma invert_typing_abs :
  forall Gamma T1 t1 T,
  <[ Gamma |-- \:T1, t1 \in T ]> ->
  forall T2 S2,
  T ===ty <{{ ||:T2,S2 }}> ->
  <[[ Gamma |-- ||:T2,S2 \in * ]]> ->
  (T1 ===ty T2) /\ <[[ Gamma |-- T1 \in * ]]> /\
  <[ Gamma ,: T1 |-- t1 \in S2 ]>.
Proof.
  intros Gamma T1 t1 T H.
  remember <{ \:T1,t1 }> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros Heqt T2 S2 Heq Hall.
  - inversion Heqt; subst.
    apply invert_tyeq_pi in Heq as [HL HR].
    apply kinding_pi_form in Hall as [HallT HallS].
    repeat split.
    + assumption.
    + assumption.
    + eapply T_Conv.
      * eassumption.
      * assumption.
      * eapply context_conv_cons_kinding.
        { eassumption. }
        { apply clos_rst1n_sym. assumption. }
        { eassumption. }
  - apply IHtyping.
    + assumption.
    + eapply clos_rst1n_trans; eassumption.
    + assumption.
Qed.

Lemma Forall2_typar_tyeq : forall Ss Ts Us,
  Forall2 (clos_refl_trans_1n Ty ty_par) Ss Us ->
  Forall2 (clos_refl_trans_1n Ty ty_par) Ts Us ->
  Forall2 ty_eq Ss Ts.
Proof.
  intros Ss Ts Us H1. generalize dependent Ts.
  induction H1; intros Ts H2.
  - inversion H2. constructor.
  - inversion H2; subst. constructor.
    + eapply clos_rst1n_trans; [ | apply clos_rst1n_sym ];
      apply clos_rst_rst1n, clos_rt_clos_rst, clos_rt1n_rt; eassumption.
    + apply IHForall2. assumption.
Qed.

Lemma typar_preserves_form_prod :
  forall Ts T,
  <{{ Prod Ts }}> ==>*ty T ->
  exists Ts',
  T = <{{ Prod Ts' }}> /\ Forall2 (clos_refl_trans_1n Ty ty_par) Ts Ts'.
Proof.
  intros. remember <{{ Prod Ts }}> as S.
  generalize dependent HeqS. generalize dependent Ts.
  induction H; intros.
  - exists Ts. split.
    + assumption.
    + apply Forall2_refl. intros. apply rt1n_refl.
  - rewrite HeqS in H. inversion H; subst.
    edestruct IHclos_refl_trans_1n as [Ts'' [HT HTs] ].
    + reflexivity.
    + exists Ts''. split.
      * assumption.
      * eapply Forall2_trans.
        { eassumption. }
        { eassumption. }
        { intros. econstructor; eassumption. }
Qed.

Lemma invert_tyeq_prod :
  forall Ss Ts,
  <{{ Prod Ss }}> ===ty <{{ Prod Ts }}> ->
  Forall2 ty_eq Ss Ts.
Proof.
  intros. apply tyeq_implies_confluence in H as [U [H1 H2] ].
  apply typar_preserves_form_prod in H1 as [Us [HU H1'] ].
  apply typar_preserves_form_prod in H2 as [Vs [HV H2'] ].
  subst U. inversion HV. subst Vs. clear HV.
  eapply Forall2_typar_tyeq; eassumption.
Qed.

Lemma invert_typing_tuple :
  forall Gamma ts T,
  <[ Gamma |-- tuple ts \in T ]> ->
  forall Ts,
  T ===ty <{{ Prod Ts }}> ->
  <[[ Gamma |-- Prod Ts \in * ]]> ->
  Forall2 (typing Gamma) ts Ts.
Proof.
  intros Gamma ts T H.
  remember <{ tuple ts }> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros Heqt Ts' Heq Hall.
  - apply IHtyping.
    + assumption.
    + eapply clos_rst1n_trans; eassumption.
    + assumption.
  - inversion Heqt; subst.
    apply invert_tyeq_prod in Heq.
    apply kinding_prod_form in Hall.
    eapply Forall2_trans.
    + eassumption.
    + apply Forall2_Forall_r_and; eassumption.
    + intros t T1 T2 Ht [HT HK]. eapply T_Conv; eassumption.
Qed.

Lemma typar_preserves_form_sum :
  forall Ts T,
  <{{ Sum Ts }}> ==>*ty T ->
  exists Ts',
  T = <{{ Sum Ts' }}> /\ Forall2 (clos_refl_trans_1n Ty ty_par) Ts Ts'.
Proof.
  intros. remember <{{ Sum Ts }}> as S.
  generalize dependent HeqS. generalize dependent Ts.
  induction H; intros.
  - exists Ts. split.
    + assumption.
    + apply Forall2_refl. intros. apply rt1n_refl.
  - rewrite HeqS in H. inversion H; subst.
    edestruct IHclos_refl_trans_1n as [Ts'' [HT HTs] ].
    + reflexivity.
    + exists Ts''. split.
      * assumption.
      * eapply Forall2_trans.
        { eassumption. }
        { eassumption. }
        { intros. econstructor; eassumption. }
Qed.

Lemma invert_tyeq_sum :
  forall Ss Ts,
  <{{ Sum Ss }}> ===ty <{{ Sum Ts }}> ->
  Forall2 ty_eq Ss Ts.
Proof.
  intros. apply tyeq_implies_confluence in H as [U [H1 H2] ].
  apply typar_preserves_form_sum in H1 as [Us [HU H1'] ].
  apply typar_preserves_form_sum in H2 as [Vs [HV H2'] ].
  subst U. inversion HV. subst Vs. clear HV.
  eapply Forall2_typar_tyeq; eassumption.
Qed.

Lemma invert_typing_inj :
  forall Gamma i v T,
  <[ Gamma |-- inj i v \in T ]> ->
  forall Ts,
  T ===ty <{{ Sum Ts }}> ->
  <[[ Gamma |-- Sum Ts \in * ]]> ->
  exists Ti, nth_error Ts i = Some Ti /\ <[ Gamma |-- v \in Ti ]>.
Proof.
  intros Gamma i v T H.
  remember <{ inj i v }> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros Heqt Ts' Heq Hall.
  - apply IHtyping.
    + assumption.
    + eapply clos_rst1n_trans; eassumption.
    + assumption.
  - inversion Heqt; subst.
    apply invert_tyeq_sum in Heq.
    apply kinding_sum_form in Hall.
    destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Heq H0) as [Ti' [HTi' HT] ].
    exists Ti'. split.
    + assumption.
    + eapply T_Conv.
      * eassumption.
      * assumption.
      * eapply Forall_nth_error in Hall; eassumption.
Qed.

(* Preservation *)
Lemma eval_implies_tmpar : forall t t', t --> t' -> t ==>tm t'.
Proof.
  intros t t' H. induction H.
  - eapply TMPAR_LamApp; try apply tmpar_refl. reflexivity.
  - constructor; [assumption | apply tmpar_refl].
  - constructor; [apply tmpar_refl | assumption].
  - constructor. apply Forall2_app.
    + apply Forall2_refl. apply tmpar_refl.
    + constructor.
      * assumption.
      * apply Forall2_refl. apply tmpar_refl.
  - eapply TMPAR_ProdElimIntro.
    + apply Forall2_refl. apply tmpar_refl.
    + assumption.
  - constructor. assumption.
  - constructor. assumption.
  - eapply TMPAR_SumElimIntro.
    + apply tmpar_refl.
    + apply Forall2_refl. apply tmpar_refl.
    + assumption.
  - constructor.
    + assumption.
    + apply Forall2_refl. apply tmpar_refl.
Qed.

Theorem preservation :
  forall Gamma t T,
  <[ Gamma |-- t \in T ]> ->
  wf_ctx Gamma ->
  forall t',
  t --> t' ->
  <[ Gamma |-- t' \in T ]>.
Proof.
  intros Gamma t T H HW. induction H using typing_ind2; intros t' Hstep.
  - inversion Hstep.
  - inversion Hstep.
  - inversion Hstep; subst.
    + pose proof (regularity _ _ _ H HW) as Hall.
      eapply invert_typing_abs in H as [HeqT0T [HT0k Ht] ].
      * eapply pop_subst_typing.
        { eassumption. }
        { eapply T_Conv.
          - eassumption.
          - apply clos_rst1n_sym. eassumption.
          - assumption. }
      * apply rst1n_refl.
      * assumption.
    + eapply T_App.
      * apply IHtyping1; assumption.
      * assumption.
      * reflexivity.
    + eapply T_Conv.
      * eapply T_App.
        { eassumption. }
        { apply IHtyping2; assumption. }
        { reflexivity. }
      * apply clos_rst1n_sym. eapply rst1n_trans.
        { left. apply tytmbetared_typar_lemma.
          - apply typar_refl.
          - apply eval_implies_tmpar. eassumption. }
        { apply rst1n_refl. }
      * eapply pop_subst_kinding.
        { pose proof (regularity _ _ _ H HW) as HallK.
          apply kinding_pi_form in HallK as [HKT HKS]. eassumption. }
        { assumption. }
  - eapply T_Conv.
    + apply IHtyping; assumption.
    + assumption.
    + assumption.
  - inversion Hstep; subst.
    apply T_Tuple.
    eapply Forall2_replace.
    + eassumption.
    + intros x y [Hx _]. assumption.
    + intros y [_ IH]. apply IH; assumption.
  - inversion Hstep; subst.
    + pose proof (regularity _ _ _ H HW) as Hall.
      pose proof (invert_typing_tuple _ _ _ H Ts (rst1n_refl _ _ _) Hall) as HF.
      destruct (Forall2_nth_error_l _ _ _ _ _ _ _ HF H5) as [Ti' [HTi' Ht] ].
      rewrite H0 in HTi'. inversion HTi'. subst. assumption.
    + eapply T_Proj.
      * apply IHtyping; assumption.
      * assumption.
  - inversion Hstep; subst.
    eapply T_Inj.
    + apply IHtyping; assumption.
    + assumption.
    + assumption.
  - inversion Hstep; subst.
    + pose proof (regularity _ _ _ H HW) as Hall.
      destruct (invert_typing_inj _ _ _ _ H Ts (rst1n_refl _ _ _) Hall) as [Ti [HTi Hv] ].
      eapply T_App.
      * eapply H3; eassumption.
      * assumption.
      * unfold ty_tm_betared, ty_inj_subst. asolve.
    + eapply T_Conv.
      * eapply T_Case.
        { apply IHtyping; assumption. }
        { reflexivity. }
        { eassumption. }
        { assumption. }
        { assumption. }
        { reflexivity. }
      * apply clos_rst1n_sym. eapply rst1n_trans.
        { left. apply tytmbetared_typar_lemma.
          - apply typar_refl.
          - apply eval_implies_tmpar. eassumption. }
        { apply rst1n_refl. }
      * eapply pop_subst_kinding; eassumption.
  - inversion Hstep.
Qed.

(* Progress *)
Lemma typar_type_form :
  forall T T' f,
  T ==>ty T' ->
  ty_form_of_type T = Some f ->
  ty_form_of_type T' = Some f.
Proof.
  intros T T' f H. destruct H; simpl; intros; try discriminate; assumption.
Qed.

Lemma multi_typar_type_form :
  forall T T' f,
  T ==>*ty T' ->
  ty_form_of_type T = Some f ->
  ty_form_of_type T' = Some f.
Proof.
  intros T T' f H. induction H; intros.
  - assumption.
  - apply IHclos_refl_trans_1n. eapply typar_type_form; eassumption.
Qed.

Lemma tyeq_type_form :
  forall T U f1 f2,
  T ===ty U ->
  ty_form_of_type T = Some f1 ->
  ty_form_of_type U = Some f2 ->
  f1 = f2.
Proof.
  intros T U f1 f2 H HT HU.
  apply tyeq_implies_confluence in H as [V [H1 H2] ].
  eapply multi_typar_type_form in H1; try eassumption.
  eapply multi_typar_type_form in H2; try eassumption.
  rewrite H1 in H2. inversion H2. reflexivity.
Qed.

Lemma typing_tyeq_canonical_forms_agree :
  forall Gamma t T f1,
  <[ Gamma |-- t \in T ]> ->
  ty_form_of_term t = Some f1 ->
  forall U f2,
  T ===ty U ->
  ty_form_of_type U = Some f2 ->
  f1 = f2.
Proof.
  intros Gamma t T f1 H.
  induction H; simpl; intros Ht U f2 HU Hf2; try discriminate;
  try (inversion Ht; eapply tyeq_type_form; try eassumption; reflexivity).
  eapply IHtyping.
  - assumption.
  - eapply clos_rst1n_trans; eassumption.
  - eassumption.
Qed.

Lemma typing_canonical_forms_agree :
  forall Gamma t T f1 f2,
  <[ Gamma |-- t \in T ]> ->
  ty_form_of_term t = Some f1 ->
  ty_form_of_type T = Some f2 ->
  f1 = f2.
Proof.
  intros Gamma t T f1 f2 H Ht HT.
  eapply typing_tyeq_canonical_forms_agree.
  - eassumption.
  - assumption.
  - apply rst1n_refl.
  - assumption.
Qed.

Lemma typing_tuple_length :
  forall Gamma ts T,
  <[ Gamma |-- tuple ts \in T ]> ->
  forall Ts,
  T ===ty <{{ Prod Ts }}> ->
  length ts = length Ts.
Proof.
  intros Gamma ts T H.
  remember <{ tuple ts }> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros Heqt Ts' Heq.
  - apply IHtyping.
    + assumption.
    + eapply clos_rst1n_trans; eassumption.
  - inversion Heqt; subst.
    apply invert_tyeq_prod in Heq.
    apply Forall2_length in H. apply Forall2_length in Heq.
    rewrite H. assumption.
Qed.

Lemma typing_inj_index :
  forall Gamma i v T,
  <[ Gamma |-- inj i v \in T ]> ->
  forall Ts,
  T ===ty <{{ Sum Ts }}> ->
  exists Ti, nth_error Ts i = Some Ti.
Proof.
  intros Gamma i v T H.
  remember <{ inj i v }> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros Heqt Ts' Heq.
  - apply IHtyping.
    + assumption.
    + eapply clos_rst1n_trans; eassumption.
  - inversion Heqt; subst.
    apply invert_tyeq_sum in Heq.
    destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Heq H0) as [Ti' [HTi' _] ].
    exists Ti'. assumption.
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
  forall Gamma t T,
  (forall x, tm_lookup Gamma x = None) ->
  <[ Gamma |-- t \in T ]> ->
  value t \/ exists t', t --> t'.
Proof.
  intros Gamma t T HG H.
  generalize dependent HG.
  induction H using typing_ind2; intros.
  - rewrite HG in H. discriminate H.
  - left. apply v_abs.
  - right. destruct (IHtyping1 HG) as [Hv1 | [t1' Hs1] ].
    + destruct (IHtyping2 HG) as [Hv2 | [t2' Hs2] ].
      * destruct Hv1;
        try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
        eexists. apply EV_LamApp. assumption.
      * eexists. apply EV_AppR; eassumption.
    + eexists. apply EV_AppL. eassumption.
  - apply IHtyping. assumption.
  - destruct (list_progress ts) as [Hvs | [vs [t [t' [ts' [Heq [Hvs Hs] ] ] ] ] ] ].
    + eapply Forall2_Forall_l; try eassumption.
      intros x y [_ IH]. apply IH. assumption.
    + left. apply v_tuple. assumption.
    + right. subst ts. eexists. apply EV_ProdIntro; eassumption.
  - right. destruct (IHtyping HG) as [Hv1 | [t1' Hs1] ].
    + destruct Hv1;
      try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
      pose proof (typing_tuple_length _ _ _ H Ts (rst1n_refl _ _ _)) as Hlen.
      destruct (nth_error ts i) as [v|] eqn:Hv.
      * eexists. eapply EV_ProdElimIntro; eassumption.
      * apply nth_error_None in Hv. rewrite Hlen in Hv.
        apply nth_error_None in Hv. rewrite H0 in Hv. discriminate Hv.
    + eexists. apply EV_ProdElim. eassumption.
  - destruct (IHtyping HG) as [Hv1 | [t1' Hs1] ].
    + left. apply v_inj. assumption.
    + right. eexists. apply EV_SumIntro. eassumption.
  - right. destruct (IHtyping HG) as [Hv1 | [t1' Hs1] ].
    + destruct Hv1;
      try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
      destruct (typing_inj_index _ _ _ _ H Ts (rst1n_refl _ _ _)) as [Ti HTi].
      destruct (nth_error ts i) as [t|] eqn:Ht.
      * eexists. eapply EV_SumElimIntro; eassumption.
      * apply nth_error_None in Ht. rewrite H2 in Ht.
        apply nth_error_None in Ht. rewrite HTi in Ht. discriminate Ht.
    + eexists. apply EV_SumElimL. eassumption.
  - left. apply v_unit.
Qed.
