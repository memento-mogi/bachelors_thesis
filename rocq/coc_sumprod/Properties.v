From Stdlib Require Import List FunctionalExtensionality Relations.
From Common Require Import ListLemmas RelationLemmas.
From CoCSumProd Require Export Definitions.

(* Properties *)

(* Basic lemmas on term/type/kind parallel reduction and equivalence *)
Definition typar_append := rt1n_append Ty ty_par.

Lemma par_refl :
  (forall K, K ==>ki K) /\ (forall T, T ==>ty T) /\ (forall t, t ==>tm t).
Proof.
  apply Ki_Ty_Tm_mutind2; intros; constructor; try assumption;
  apply Forall_Forall2_diag; assumption.
Qed.

Definition kipar_refl := proj1 par_refl.
Definition typar_refl := proj1 (proj2 par_refl).
Definition tmpar_refl := proj2 (proj2 par_refl).

(* Renaming *)

Lemma ren_tm_tm_betared : forall t v xi_Ty xi_Tm,
  ren_Tm xi_Ty xi_Tm (tm_tm_betared t v) =
  tm_tm_betared (ren_Tm (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm) t) (ren_Tm xi_Ty xi_Tm v).
Proof.
  intros. unfold tm_tm_betared. asolve.
Qed.

Lemma ren_tm_ty_betared : forall t T xi_Ty xi_Tm,
  ren_Tm xi_Ty xi_Tm (tm_ty_betared t T) =
  tm_ty_betared (ren_Tm (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm) t) (ren_Ty xi_Ty xi_Tm T).
Proof.
  intros. unfold tm_ty_betared. asolve.
Qed.

Lemma ren_ty_tm_betared : forall T v xi_Ty xi_Tm,
  ren_Ty xi_Ty xi_Tm (ty_tm_betared T v) =
  ty_tm_betared (ren_Ty (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm) T) (ren_Tm xi_Ty xi_Tm v).
Proof.
  intros. unfold ty_tm_betared. asolve.
Qed.

Lemma ren_ty_ty_betared : forall T S xi_Ty xi_Tm,
  ren_Ty xi_Ty xi_Tm (ty_ty_betared T S) =
  ty_ty_betared (ren_Ty (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm) T) (ren_Ty xi_Ty xi_Tm S).
Proof.
  intros. unfold ty_ty_betared. asolve.
Qed.

Lemma ren_ki_tm_betared : forall K v xi_Ty xi_Tm,
  ren_Ki xi_Ty xi_Tm (ki_tm_betared K v) =
  ki_tm_betared (ren_Ki (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm) K) (ren_Tm xi_Ty xi_Tm v).
Proof.
  intros. unfold ki_tm_betared. asolve.
Qed.

Lemma ren_ki_ty_betared : forall K S xi_Ty xi_Tm,
  ren_Ki xi_Ty xi_Tm (ki_ty_betared K S) =
  ki_ty_betared (ren_Ki (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm) K) (ren_Ty xi_Ty xi_Tm S).
Proof.
  intros. unfold ki_ty_betared. asolve.
Qed.

Lemma ren_ty_inj_subst : forall T i xi_Ty xi_Tm,
  ren_Ty (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm) (ty_inj_subst T i) =
  ty_inj_subst (ren_Ty (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm) T) i.
Proof.
  intros. unfold ty_inj_subst. asolve.
Qed.

Lemma ren_par :
  (forall t t',
   t ==>tm t' ->
   forall xi_Ty xi_Tm,
   (ren_Tm xi_Ty xi_Tm t) ==>tm (ren_Tm xi_Ty xi_Tm t'))
  /\
  (forall T T',
   T ==>ty T' ->
   forall xi_Ty xi_Tm,
   (ren_Ty xi_Ty xi_Tm T) ==>ty (ren_Ty xi_Ty xi_Tm T'))
  /\
  (forall K K',
   K ==>ki K' ->
   forall xi_Ty xi_Tm,
   (ren_Ki xi_Ty xi_Tm K) ==>ki (ren_Ki xi_Ty xi_Tm K')).
Proof.
  apply tm_ty_ki_par_mutind2; intros; asolve;
  try (constructor; fail); try (constructor; [apply H | apply H0]; fail).
  - subst t'. eapply TMPAR_LamApp.
    + apply H.
    + apply H0.
    + apply ren_tm_tm_betared.
  - subst t'. eapply TMPAR_TypeLamApp.
    + apply H.
    + apply H0.
    + apply ren_tm_ty_betared.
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
  - subst S. eapply TYPAR_LamApp.
    + apply H.
    + apply H0.
    + apply ren_ty_tm_betared.
  - subst S. eapply TYPAR_TypeLamApp.
    + apply H.
    + apply H0.
    + apply ren_ty_ty_betared.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
  - subst S. eapply TYPAR_ListAppList.
    + apply H.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
    + simpl. repeat (rewrite map_map). reflexivity.
  - constructor. apply H.
  - constructor. apply H.
  - constructor. apply H.
Qed.

Definition ren_tmpar := proj1 ren_par.
Definition ren_typar := proj1 (proj2 ren_par).
Definition ren_kipar := proj2 (proj2 ren_par).

Lemma ren_tyeq : forall T1 T2,
  T1 ===ty T2 ->
  forall xi_Ty xi_Tm,
  (ren_Ty xi_Ty xi_Tm T1) ===ty (ren_Ty xi_Ty xi_Tm T2).
Proof.
  intros T1 T2 H. induction H as [T | T1 T2 T3 H H0 IH]; intros.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply ren_typar; eassumption.
    + apply IH.
Qed.

Lemma ren_kieq : forall K J,
  K ===ki J ->
  forall xi_Ty xi_Tm,
  (ren_Ki xi_Ty xi_Tm K) ===ki (ren_Ki xi_Ty xi_Tm J).
Proof.
  intros K J H. induction H as [K | K1 K2 K3 H H0 IH]; intros.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply ren_kipar; eassumption.
    + apply IH.
Qed.

(* lookups in a context extended *)
Lemma tm_lookup_tmshift : forall Gamma x,
  tm_lookup (map tmshift_decl Gamma) x = option_map (ren_Ty id Datatypes.S) (tm_lookup Gamma x).
Proof.
  intros Gamma. induction Gamma as [|[K|T] Gamma' IH]; intros [|x]; asolve.
Qed.

Lemma ty_lookup_tmshift : forall Gamma X,
  ty_lookup (map tmshift_decl Gamma) X = option_map (ren_Ki id Datatypes.S) (ty_lookup Gamma X).
Proof.
  intros Gamma. induction Gamma as [|[K|T] Gamma' IH]; intros [|x]; asolve.
Qed.

Lemma tm_lookup_tyshift : forall Gamma x,
  tm_lookup (map tyshift_decl Gamma) x = option_map (ren_Ty Datatypes.S id) (tm_lookup Gamma x).
Proof.
  intros Gamma. induction Gamma as [|[K|T] Gamma' IH]; intros [|x]; asolve.
Qed.

Lemma ty_lookup_tyshift : forall Gamma X,
  ty_lookup (map tyshift_decl Gamma) X = option_map (ren_Ki Datatypes.S id) (ty_lookup Gamma X).
Proof.
  intros Gamma. induction Gamma as [|[K|T] Gamma' IH]; intros [|x]; asolve.
Qed.

Lemma tm_lookup_up_push : forall Gamma Gamma' xi_Ty xi_Tm T,
  (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi_Tm x) = Some (ren_Ty xi_Ty xi_Tm S)) ->
  forall x S,
    tm_lookup (Gamma ,: T) x = Some S ->
    tm_lookup (Gamma' ,: {ren_Ty xi_Ty xi_Tm T}) (upRen_Tm_Tm xi_Tm x)
    = Some (ren_Ty (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm) S).
Proof.
  intros Gamma Gamma' xi_Ty xi_Tm T Hxi x S Hx.
  destruct x as [|x'].
  - inversion Hx. asolve.
  - simpl in Hx. rewrite tm_lookup_tmshift in Hx.
    destruct (tm_lookup Gamma x') as [S1|] eqn:EqG; try discriminate.
    inversion Hx. asolve.
    rewrite tm_lookup_tmshift. rewrite (Hxi x' S1 EqG). asolve.
Qed.

Lemma ty_lookup_up_push : forall Gamma Gamma' xi_Ty xi_Tm T,
  (forall X K, ty_lookup Gamma X = Some K -> ty_lookup Gamma' (xi_Ty X) = Some (ren_Ki xi_Ty xi_Tm K)) ->
  forall X K,
    ty_lookup (Gamma ,: T) X = Some K ->
    ty_lookup (Gamma' ,: {ren_Ty xi_Ty xi_Tm T}) (upRen_Tm_Ty xi_Ty X)
    = Some (ren_Ki (upRen_Tm_Ty xi_Ty) (upRen_Tm_Tm xi_Tm) K).
Proof.
  intros Gamma Gamma' xi_Ty xi_Tm T Hxi X K HX.
  simpl in HX. rewrite ty_lookup_tmshift in HX.
  destruct (ty_lookup Gamma X) as [K1|] eqn:EqG; try discriminate.
  inversion HX.
  simpl. rewrite ty_lookup_tmshift. asolve.
  rewrite (Hxi X K1 EqG). simpl. asolve.
Qed.

Lemma tm_lookup_up_push_ty : forall Gamma Gamma' xi_Ty xi_Tm K,
  (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi_Tm x) = Some (ren_Ty xi_Ty xi_Tm S)) ->
  forall x S,
    tm_lookup (Gamma ,:: K) x = Some S ->
    tm_lookup (Gamma' ,:: {ren_Ki xi_Ty xi_Tm K}) (upRen_Ty_Tm xi_Tm x)
    = Some (ren_Ty (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm) S).
Proof.
  intros Gamma Gamma' xi_Ty xi_Tm K Hxi x S Hx.
  simpl in Hx. rewrite tm_lookup_tyshift in Hx.
  destruct (tm_lookup Gamma x) as [S1|] eqn:EqG; try discriminate.
  inversion Hx.
  simpl. rewrite tm_lookup_tyshift. asolve.
  rewrite (Hxi x S1 EqG). asolve.
Qed.

Lemma ty_lookup_up_push_ty : forall Gamma Gamma' xi_Ty xi_Tm K,
  (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' (xi_Ty X) = Some (ren_Ki xi_Ty xi_Tm J)) ->
  forall X J,
    ty_lookup (Gamma ,:: K) X = Some J ->
    ty_lookup (Gamma' ,:: {ren_Ki xi_Ty xi_Tm K}) (upRen_Ty_Ty xi_Ty X)
    = Some (ren_Ki (upRen_Ty_Ty xi_Ty) (upRen_Ty_Tm xi_Tm) J).
Proof.
  intros Gamma Gamma' xi_Ty xi_Tm K Hxi X J HX.
  destruct X as [|X'].
  - inversion HX. asolve.
  - simpl in HX. rewrite ty_lookup_tyshift in HX.
    destruct (ty_lookup Gamma X') as [J1|] eqn:EqG; try discriminate.
    inversion HX. asolve.
    rewrite ty_lookup_tyshift. rewrite (Hxi X' J1 EqG). asolve.
Qed.

Lemma ren_wf_kind_kinding_typing :
  (forall Gamma K,
   <[| Gamma |-- K |]> ->
   forall Gamma' xi_Ty xi_Tm,
   (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi_Tm x) = Some (ren_Ty xi_Ty xi_Tm S)) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' (xi_Ty X) = Some (ren_Ki xi_Ty xi_Tm J)) ->
   <[| Gamma' |-- {ren_Ki xi_Ty xi_Tm K} |]>)
  /\
  (forall Gamma T K,
   <[[ Gamma |-- T \in K ]]> ->
   forall Gamma' xi_Ty xi_Tm,
   (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi_Tm x) = Some (ren_Ty xi_Ty xi_Tm S)) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' (xi_Ty X) = Some (ren_Ki xi_Ty xi_Tm J)) ->
   <[[ Gamma' |-- {ren_Ty xi_Ty xi_Tm T} \in {ren_Ki xi_Ty xi_Tm K} ]]>)
  /\
  (forall Gamma t T,
   <[ Gamma |-- t \in T ]> ->
   forall Gamma' xi_Ty xi_Tm,
   (forall x S, tm_lookup Gamma x = Some S -> tm_lookup Gamma' (xi_Tm x) = Some (ren_Ty xi_Ty xi_Tm S)) ->
   (forall X J, ty_lookup Gamma X = Some J -> ty_lookup Gamma' (xi_Ty X) = Some (ren_Ki xi_Ty xi_Tm J)) ->
   <[ Gamma' |-- {ren_Tm xi_Ty xi_Tm t} \in {ren_Ty xi_Ty xi_Tm T} ]>).
Proof.
  apply wf_kind_kinding_typing_mutind2; intros; simpl.
  - apply WfK_Star.
  - subst GammaS. eapply WfK_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push. assumption.
      * apply ty_lookup_up_push. assumption.
  - subst GammaS. eapply WfK_TPi.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push_ty. assumption.
      * apply ty_lookup_up_push_ty. assumption.
  - apply WfK_List. apply H; assumption.
  - apply K_Var. apply H0. assumption.
  - subst GammaS. eapply K_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push. assumption.
      * apply ty_lookup_up_push. assumption.
  - subst GammaS. eapply K_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push. assumption.
      * apply ty_lookup_up_push. assumption.
  - subst K'. eapply K_App.
    + apply H; assumption.
    + apply H0; assumption.
    + apply ren_ki_tm_betared.
  - subst GammaS. eapply K_All.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push_ty. assumption.
      * apply ty_lookup_up_push_ty. assumption.
  - subst GammaS. eapply K_TAbs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push_ty. assumption.
      * apply ty_lookup_up_push_ty. assumption.
  - subst K''. eapply K_TApp.
    + apply H; assumption.
    + apply H0; assumption.
    + apply ren_ki_ty_betared.
  - eapply K_Conv.
    + apply H; assumption.
    + apply ren_kieq. assumption.
    + apply H0; assumption.
  - apply K_List.
    eapply Forall_map_l; try eassumption.
    intros x [_ IH]. apply IH; assumption.
  - eapply K_ListApp.
    + replace <{| {ren_Ki xi_Ty xi_Tm K2} ~> {ren_Ki xi_Ty xi_Tm K1} |}>
        with (ren_Ki xi_Ty xi_Tm <{| K2 ~> K1 |}>) by asolve.
      apply H; assumption.
    + apply H0; assumption.
  - apply K_Prod. apply H; assumption.
  - apply K_Sum. apply H; assumption.
  - apply K_Unit.
  - apply T_Var. apply H. assumption.
  - subst GammaS. eapply T_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push. assumption.
      * apply ty_lookup_up_push. assumption.
  - subst S'. eapply T_App.
    + apply H; assumption.
    + apply H0; assumption.
    + apply ren_ty_tm_betared.
  - subst GammaS. eapply T_TAbs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_up_push_ty. assumption.
      * apply ty_lookup_up_push_ty. assumption.
  - subst T'. eapply T_TApp.
    + apply H; assumption.
    + apply H0; assumption.
    + apply ren_ty_ty_betared.
  - eapply T_Conv.
    + apply H; assumption.
    + apply ren_tyeq. assumption.
    + apply H0; assumption.
  - apply T_Tuple.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH; assumption.
  - eapply T_Proj.
    + apply H; assumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - eapply T_Inj.
    + apply H; assumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
    + apply H0; assumption.
  - subst GammaS S'. eapply T_Case.
    + simpl in H. apply H; assumption.
    + reflexivity.
    + eapply H0.
      * apply (tm_lookup_up_push _ _ _ _ <{{ Sum {TyList Ts} }}>). assumption.
      * apply (ty_lookup_up_push _ _ _ _ <{{ Sum {TyList Ts} }}>). assumption.
    + rewrite length_map. rewrite length_map. assumption.
    + intros i ti' Ti' Hti HTi.
      rewrite nth_error_map in Hti. rewrite nth_error_map in HTi.
      destruct (nth_error ts i) as [ti|] eqn:Hti'; inversion Hti.
      destruct (nth_error Ts i) as [Ti|] eqn:HTi'; inversion HTi.
      rewrite <- ren_ty_inj_subst. apply H3; assumption.
    + apply ren_ty_tm_betared.
  - apply T_Unit.
Qed.

Definition ren_wf_kind := proj1 ren_wf_kind_kinding_typing.
Definition ren_kinding := proj1 (proj2 ren_wf_kind_kinding_typing).
Definition ren_typing := proj2 (proj2 ren_wf_kind_kinding_typing).

(* weakening by one declaration *)
Lemma weaken_tm_ren_kinding : forall Gamma T K S K',
  <[[ Gamma |-- T \in K ]]> ->
  K' = ren_Ki id Datatypes.S K ->
  <[[ Gamma ,: S |-- {ren_Ty id Datatypes.S T} \in K' ]]>.
Proof.
  intros Gamma T K S K' H HK. subst K'.
  eapply ren_kinding.
  - eassumption.
  - intros y T' Hy. simpl. rewrite tm_lookup_tmshift. rewrite Hy. reflexivity.
  - intros X J HX. simpl. rewrite ty_lookup_tmshift.
    change (id X) with X. rewrite HX. reflexivity.
Qed.

Lemma weaken_tm_ren_typing : forall Gamma t T S T',
  <[ Gamma |-- t \in T ]> ->
  T' = ren_Ty id Datatypes.S T ->
  <[ Gamma ,: S |-- {ren_Tm id Datatypes.S t} \in T' ]>.
Proof.
  intros Gamma t T S T' H HT. subst T'.
  eapply ren_typing.
  - eassumption.
  - intros y T' Hy. simpl. rewrite tm_lookup_tmshift. rewrite Hy. reflexivity.
  - intros X J HX. simpl. rewrite ty_lookup_tmshift.
    change (id X) with X. rewrite HX. reflexivity.
Qed.

Lemma weaken_ty_ren_kinding : forall Gamma T K J K',
  <[[ Gamma |-- T \in K ]]> ->
  K' = ren_Ki Datatypes.S id K ->
  <[[ Gamma ,:: J |-- {ren_Ty Datatypes.S id T} \in K' ]]>.
Proof.
  intros Gamma T K J K' H HK. subst K'.
  eapply ren_kinding.
  - eassumption.
  - intros y T' Hy. simpl. rewrite tm_lookup_tyshift.
    change (id y) with y. rewrite Hy. reflexivity.
  - intros X J' HX. simpl. rewrite ty_lookup_tyshift. rewrite HX. reflexivity.
Qed.

Lemma weaken_ty_ren_typing : forall Gamma t T J T',
  <[ Gamma |-- t \in T ]> ->
  T' = ren_Ty Datatypes.S id T ->
  <[ Gamma ,:: J |-- {ren_Tm Datatypes.S id t} \in T' ]>.
Proof.
  intros Gamma t T J T' H HT. subst T'.
  eapply ren_typing.
  - eassumption.
  - intros y T' Hy. simpl. rewrite tm_lookup_tyshift.
    change (id y) with y. rewrite Hy. reflexivity.
  - intros X J' HX. simpl. rewrite ty_lookup_tyshift. rewrite HX. reflexivity.
Qed.

Lemma weaken_ty_ren_wf_kind : forall Gamma K J,
  <[| Gamma |-- K |]> ->
  <[| Gamma ,:: J |-- {ren_Ki Datatypes.S id K} |]>.
Proof.
  intros Gamma K J H.
  eapply ren_wf_kind.
  - eassumption.
  - intros y T' Hy. simpl. rewrite tm_lookup_tyshift.
    change (id y) with y. rewrite Hy. reflexivity.
  - intros X J' HX. simpl. rewrite ty_lookup_tyshift. rewrite HX. reflexivity.
Qed.

(* Substitution *)

Lemma subst_tm_tm_betared : forall t v sigma_Ty sigma_Tm,
  subst_Tm sigma_Ty sigma_Tm (tm_tm_betared t v) =
  tm_tm_betared (subst_Tm (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) t) (subst_Tm sigma_Ty sigma_Tm v).
Proof.
  intros. unfold tm_tm_betared. asolve.
  apply ext_Tm; intros [|n]; asolve.
Qed.

Lemma subst_tm_ty_betared : forall t T sigma_Ty sigma_Tm,
  subst_Tm sigma_Ty sigma_Tm (tm_ty_betared t T) =
  tm_ty_betared (subst_Tm (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) t) (subst_Ty sigma_Ty sigma_Tm T).
Proof.
  intros. unfold tm_ty_betared. asolve.
  apply ext_Tm; intros [|n]; asolve.
Qed.

Lemma subst_ty_tm_betared : forall T v sigma_Ty sigma_Tm,
  subst_Ty sigma_Ty sigma_Tm (ty_tm_betared T v) =
  ty_tm_betared (subst_Ty (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) T) (subst_Tm sigma_Ty sigma_Tm v).
Proof.
  intros. unfold ty_tm_betared. asolve.
  apply ext_Ty; intros [|n]; asolve.
Qed.

Lemma subst_ty_ty_betared : forall T S sigma_Ty sigma_Tm,
  subst_Ty sigma_Ty sigma_Tm (ty_ty_betared T S) =
  ty_ty_betared (subst_Ty (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) T) (subst_Ty sigma_Ty sigma_Tm S).
Proof.
  intros. unfold ty_ty_betared. asolve.
  apply ext_Ty; intros [|n]; asolve.
Qed.

Lemma subst_ki_tm_betared : forall K v sigma_Ty sigma_Tm,
  subst_Ki sigma_Ty sigma_Tm (ki_tm_betared K v) =
  ki_tm_betared (subst_Ki (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) K) (subst_Tm sigma_Ty sigma_Tm v).
Proof.
  intros. unfold ki_tm_betared. asolve.
  apply ext_Ki; intros [|n]; asolve.
Qed.

Lemma subst_ki_ty_betared : forall K S sigma_Ty sigma_Tm,
  subst_Ki sigma_Ty sigma_Tm (ki_ty_betared K S) =
  ki_ty_betared (subst_Ki (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) K) (subst_Ty sigma_Ty sigma_Tm S).
Proof.
  intros. unfold ki_ty_betared. asolve.
  apply ext_Ki; intros [|n]; asolve.
Qed.

Lemma subst_ty_inj_subst : forall T i sigma_Ty sigma_Tm,
  subst_Ty (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) (ty_inj_subst T i) =
  ty_inj_subst (subst_Ty (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) T) i.
Proof.
  intros. unfold ty_inj_subst. asolve.
  apply ext_Ty; intros [|n]; substify; asolve.
Qed.

Lemma subst_par :
  (forall t t',
   t ==>tm t' ->
   forall sigma_Ty sigma_Tm,
   (subst_Tm sigma_Ty sigma_Tm t) ==>tm (subst_Tm sigma_Ty sigma_Tm t'))
  /\
  (forall T T',
   T ==>ty T' ->
   forall sigma_Ty sigma_Tm,
   (subst_Ty sigma_Ty sigma_Tm T) ==>ty (subst_Ty sigma_Ty sigma_Tm T'))
  /\
  (forall K K',
   K ==>ki K' ->
   forall sigma_Ty sigma_Tm,
   (subst_Ki sigma_Ty sigma_Tm K) ==>ki (subst_Ki sigma_Ty sigma_Tm K')).
Proof.
  apply tm_ty_ki_par_mutind2; intros; asolve;
  try (constructor; fail); try (constructor; [apply H | apply H0]; fail);
  try apply tmpar_refl; try apply typar_refl.
  - subst t'. eapply TMPAR_LamApp.
    + apply H.
    + apply H0.
    + apply subst_tm_tm_betared.
  - subst t'. eapply TMPAR_TypeLamApp.
    + apply H.
    + apply H0.
    + apply subst_tm_ty_betared.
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
  - subst S. eapply TYPAR_LamApp.
    + apply H.
    + apply H0.
    + apply subst_ty_tm_betared.
  - subst S. eapply TYPAR_TypeLamApp.
    + apply H.
    + apply H0.
    + apply subst_ty_ty_betared.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH.
  - subst S. eapply TYPAR_ListAppList.
    + apply H.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH.
    + simpl. repeat (rewrite map_map). reflexivity.
  - constructor. apply H.
  - constructor. apply H.
  - constructor. apply H.
Qed.

Definition subst_typar := proj1 (proj2 subst_par).
Definition subst_kipar := proj2 (proj2 subst_par).

Lemma subst_tyeq : forall T1 T2,
  T1 ===ty T2 ->
  forall sigma_Ty sigma_Tm,
  (subst_Ty sigma_Ty sigma_Tm T1) ===ty (subst_Ty sigma_Ty sigma_Tm T2).
Proof.
  intros T1 T2 H. induction H as [T | T1 T2 T3 H H0 IH]; intros.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply subst_typar; eassumption.
    + apply IH.
Qed.

Lemma subst_kieq : forall K J,
  K ===ki J ->
  forall sigma_Ty sigma_Tm,
  (subst_Ki sigma_Ty sigma_Tm K) ===ki (subst_Ki sigma_Ty sigma_Tm J).
Proof.
  intros K J H. induction H as [K | K1 K2 K3 H H0 IH]; intros.
  - apply rst1n_refl.
  - eapply rst1n_trans.
    + destruct H; [left | right]; apply subst_kipar; eassumption.
    + apply IH.
Qed.

Lemma tm_lookup_subst_push : forall Gamma Gamma' sigma_Ty sigma_Tm T,
  (forall x S, tm_lookup Gamma x = Some S ->
   <[ Gamma' |-- {sigma_Tm x} \in {subst_Ty sigma_Ty sigma_Tm S} ]>) ->
  forall x S,
    tm_lookup (Gamma ,: T) x = Some S ->
    <[ Gamma' ,: {subst_Ty sigma_Ty sigma_Tm T} |-- {up_Tm_Tm sigma_Tm x}
       \in {subst_Ty (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) S} ]>.
Proof.
  intros Gamma Gamma' sigma_Ty sigma_Tm T Hsig x S Hx.
  destruct x as [|x'].
  - inversion Hx. asolve. apply T_Var. asolve.
  - simpl in Hx. rewrite tm_lookup_tmshift in Hx.
    destruct (tm_lookup Gamma x') as [S1|] eqn:EqG; try discriminate.
    inversion Hx.
    eapply weaken_tm_ren_typing.
    + eapply Hsig. eassumption.
    + asolve.
Qed.

Lemma ty_lookup_subst_push : forall Gamma Gamma' sigma_Ty sigma_Tm T,
  (forall X K, ty_lookup Gamma X = Some K ->
   <[[ Gamma' |-- {sigma_Ty X} \in {subst_Ki sigma_Ty sigma_Tm K} ]]>) ->
  forall X K,
    ty_lookup (Gamma ,: T) X = Some K ->
    <[[ Gamma' ,: {subst_Ty sigma_Ty sigma_Tm T} |-- {up_Tm_Ty sigma_Ty X}
        \in {subst_Ki (up_Tm_Ty sigma_Ty) (up_Tm_Tm sigma_Tm) K} ]]>.
Proof.
  intros Gamma Gamma' sigma_Ty sigma_Tm T Hsig X K HX.
  simpl in HX. rewrite ty_lookup_tmshift in HX.
  destruct (ty_lookup Gamma X) as [K1|] eqn:EqG; try discriminate.
  inversion HX.
  eapply weaken_tm_ren_kinding.
  - eapply Hsig. eassumption.
  - asolve.
Qed.

Lemma tm_lookup_subst_push_ty : forall Gamma Gamma' sigma_Ty sigma_Tm K,
  (forall x S, tm_lookup Gamma x = Some S ->
   <[ Gamma' |-- {sigma_Tm x} \in {subst_Ty sigma_Ty sigma_Tm S} ]>) ->
  forall x S,
    tm_lookup (Gamma ,:: K) x = Some S ->
    <[ Gamma' ,:: {subst_Ki sigma_Ty sigma_Tm K} |-- {up_Ty_Tm sigma_Tm x}
       \in {subst_Ty (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) S} ]>.
Proof.
  intros Gamma Gamma' sigma_Ty sigma_Tm K Hsig x S Hx.
  simpl in Hx. rewrite tm_lookup_tyshift in Hx.
  destruct (tm_lookup Gamma x) as [S1|] eqn:EqG; try discriminate.
  inversion Hx.
  eapply weaken_ty_ren_typing.
  - eapply Hsig. eassumption.
  - asolve.
Qed.

Lemma ty_lookup_subst_push_ty : forall Gamma Gamma' sigma_Ty sigma_Tm K,
  (forall X J, ty_lookup Gamma X = Some J ->
   <[[ Gamma' |-- {sigma_Ty X} \in {subst_Ki sigma_Ty sigma_Tm J} ]]>) ->
  forall X J,
    ty_lookup (Gamma ,:: K) X = Some J ->
    <[[ Gamma' ,:: {subst_Ki sigma_Ty sigma_Tm K} |-- {up_Ty_Ty sigma_Ty X}
        \in {subst_Ki (up_Ty_Ty sigma_Ty) (up_Ty_Tm sigma_Tm) J} ]]>.
Proof.
  intros Gamma Gamma' sigma_Ty sigma_Tm K Hsig X J HX.
  destruct X as [|X'].
  - inversion HX. asolve. apply K_Var. asolve.
  - simpl in HX. rewrite ty_lookup_tyshift in HX.
    destruct (ty_lookup Gamma X') as [J1|] eqn:EqG; try discriminate.
    inversion HX.
    eapply weaken_ty_ren_kinding.
    + eapply Hsig. eassumption.
    + asolve.
Qed.

Lemma subst_wf_kind_kinding_typing :
  (forall Gamma K,
   <[| Gamma |-- K |]> ->
   forall Gamma' sigma_Ty sigma_Tm,
   (forall x S, tm_lookup Gamma x = Some S ->
    <[ Gamma' |-- {sigma_Tm x} \in {subst_Ty sigma_Ty sigma_Tm S} ]>) ->
   (forall X J, ty_lookup Gamma X = Some J ->
    <[[ Gamma' |-- {sigma_Ty X} \in {subst_Ki sigma_Ty sigma_Tm J} ]]>) ->
   <[| Gamma' |-- {subst_Ki sigma_Ty sigma_Tm K} |]>)
  /\
  (forall Gamma T K,
   <[[ Gamma |-- T \in K ]]> ->
   forall Gamma' sigma_Ty sigma_Tm,
   (forall x S, tm_lookup Gamma x = Some S ->
    <[ Gamma' |-- {sigma_Tm x} \in {subst_Ty sigma_Ty sigma_Tm S} ]>) ->
   (forall X J, ty_lookup Gamma X = Some J ->
    <[[ Gamma' |-- {sigma_Ty X} \in {subst_Ki sigma_Ty sigma_Tm J} ]]>) ->
   <[[ Gamma' |-- {subst_Ty sigma_Ty sigma_Tm T} \in {subst_Ki sigma_Ty sigma_Tm K} ]]>)
  /\
  (forall Gamma t T,
   <[ Gamma |-- t \in T ]> ->
   forall Gamma' sigma_Ty sigma_Tm,
   (forall x S, tm_lookup Gamma x = Some S ->
    <[ Gamma' |-- {sigma_Tm x} \in {subst_Ty sigma_Ty sigma_Tm S} ]>) ->
   (forall X J, ty_lookup Gamma X = Some J ->
    <[[ Gamma' |-- {sigma_Ty X} \in {subst_Ki sigma_Ty sigma_Tm J} ]]>) ->
   <[ Gamma' |-- {subst_Tm sigma_Ty sigma_Tm t} \in {subst_Ty sigma_Ty sigma_Tm T} ]>).
Proof.
  apply wf_kind_kinding_typing_mutind2; intros; simpl.
  - apply WfK_Star.
  - subst GammaS. eapply WfK_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push. assumption.
      * apply ty_lookup_subst_push. assumption.
  - subst GammaS. eapply WfK_TPi.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push_ty. assumption.
      * apply ty_lookup_subst_push_ty. assumption.
  - apply WfK_List. apply H; assumption.
  - apply H0. assumption.
  - subst GammaS. eapply K_Pi.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push. assumption.
      * apply ty_lookup_subst_push. assumption.
  - subst GammaS. eapply K_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push. assumption.
      * apply ty_lookup_subst_push. assumption.
  - subst K'. eapply K_App.
    + apply H; assumption.
    + apply H0; assumption.
    + apply subst_ki_tm_betared.
  - subst GammaS. eapply K_All.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push_ty. assumption.
      * apply ty_lookup_subst_push_ty. assumption.
  - subst GammaS. eapply K_TAbs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push_ty. assumption.
      * apply ty_lookup_subst_push_ty. assumption.
  - subst K''. eapply K_TApp.
    + apply H; assumption.
    + apply H0; assumption.
    + apply subst_ki_ty_betared.
  - eapply K_Conv.
    + apply H; assumption.
    + apply subst_kieq. assumption.
    + apply H0; assumption.
  - apply K_List.
    eapply Forall_map_l; try eassumption.
    intros x [_ IH]. apply IH; assumption.
  - eapply K_ListApp.
  (* 等式の前提にすることでreplace回避するかあ *)
    + replace <{| {subst_Ki sigma_Ty sigma_Tm K2} ~> {subst_Ki sigma_Ty sigma_Tm K1} |}>
        with (subst_Ki sigma_Ty sigma_Tm <{| K2 ~> K1 |}>) by asolve.
      apply H; assumption.
    + apply H0; assumption.
  - apply K_Prod. apply H; assumption.
  - apply K_Sum. apply H; assumption.
  - apply K_Unit.
  - apply H. assumption.
  - subst GammaS. eapply T_Abs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push. assumption.
      * apply ty_lookup_subst_push. assumption.
  - subst S'. eapply T_App.
    + apply H; assumption.
    + apply H0; assumption.
    + apply subst_ty_tm_betared.
  - subst GammaS. eapply T_TAbs.
    + apply H; assumption.
    + reflexivity.
    + apply H0.
      * apply tm_lookup_subst_push_ty. assumption.
      * apply ty_lookup_subst_push_ty. assumption.
  - subst T'. eapply T_TApp.
    + apply H; assumption.
    + apply H0; assumption.
    + apply subst_ty_ty_betared.
  - eapply T_Conv.
    + apply H; assumption.
    + apply subst_tyeq. assumption.
    + apply H0; assumption.
  - apply T_Tuple.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH; assumption.
  - eapply T_Proj.
    + apply H; assumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - eapply T_Inj.
    + apply H; assumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
    + apply H0; assumption.
  - subst GammaS S'. eapply T_Case.
    + simpl in H. apply H; assumption.
    + reflexivity.
    + eapply H0; intros.
      * eapply tm_lookup_subst_push with (T:=<{{ Sum {TyList Ts} }}>); eassumption.
      * eapply ty_lookup_subst_push with (T:=<{{ Sum {TyList Ts} }}>); eassumption.
    + rewrite length_map. rewrite length_map. assumption.
    + intros i ti' Ti' Hti HTi.
      rewrite nth_error_map in Hti. rewrite nth_error_map in HTi.
      destruct (nth_error ts i) as [ti|] eqn:Hti'; inversion Hti.
      destruct (nth_error Ts i) as [Ti|] eqn:HTi'; inversion HTi.
      rewrite <- subst_ty_inj_subst. apply H3; assumption.
    + apply subst_ty_tm_betared.
  - apply T_Unit.
Qed.

Definition subst_kinding := proj1 (proj2 subst_wf_kind_kinding_typing).
Definition subst_typing := proj2 (proj2 subst_wf_kind_kinding_typing).

(* well-formed contexts *)
Lemma wf_ctx_tm_lookup : forall Gamma,
  wf_ctx Gamma ->
  forall x T, tm_lookup Gamma x = Some T -> <[[ Gamma |-- T \in * ]]>.
Proof.
  intros Gamma H. induction H; intros x U Hx.
  - discriminate Hx.
  - simpl in Hx. rewrite tm_lookup_tyshift in Hx.
    destruct (tm_lookup Gamma x) as [S1|] eqn:EqG; try discriminate.
    inversion Hx.
    eapply weaken_ty_ren_kinding.
    + eapply IHwf_ctx. eassumption.
    + reflexivity.
  - destruct x as [|x'].
    + inversion Hx.
      eapply weaken_tm_ren_kinding.
      * eassumption.
      * reflexivity.
    + simpl in Hx. rewrite tm_lookup_tmshift in Hx.
      destruct (tm_lookup Gamma x') as [S1|] eqn:EqG; try discriminate.
      inversion Hx.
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

Lemma kinding_all_form : forall Gamma K T J,
  <[[ Gamma |-- -/::K, T \in J ]]> ->
  <[| Gamma |-- K |]> /\
  <[[ Gamma ,:: K |-- T \in * ]]>.
Proof.
  intros Gamma K T J H.
  remember <{{ -/::K,T }}> as Ty0.
  generalize dependent HeqTy0.
  induction H; try discriminate; intros.
  - inversion HeqTy0; subst. split; assumption.
  - apply IHkinding. assumption.
Qed.

Lemma kinding_prod_form : forall Gamma T1 K,
  <[[ Gamma |-- Prod T1 \in K ]]> ->
  <[[ Gamma |-- T1 \in L * ]]>.
Proof.
  intros Gamma T1 K H.
  remember <{{ Prod T1 }}> as Ty0.
  generalize dependent HeqTy0.
  induction H; try discriminate; intros.
  - apply IHkinding. assumption.
  - inversion HeqTy0; subst. assumption.
Qed.

Lemma kinding_sum_form : forall Gamma T1 K,
  <[[ Gamma |-- Sum T1 \in K ]]> ->
  <[[ Gamma |-- T1 \in L * ]]>.
Proof.
  intros Gamma T1 K H.
  remember <{{ Sum T1 }}> as Ty0.
  generalize dependent HeqTy0.
  induction H; try discriminate; intros.
  - apply IHkinding. assumption.
  - inversion HeqTy0; subst. assumption.
Qed.

Lemma kieq_list_form : forall K K',
  K ===ki K' ->
  forall K1, K = <{| L K1 |}> ->
  exists K2, K' = <{| L K2 |}> /\ (K1 ===ki K2).
Proof.
  intros K K' H. induction H as [K | K K'' K' H HK IH]; intros K1 Heq.
  - exists K1. split.
    + assumption.
    + apply rst1n_refl.
  - subst K. destruct H as [H | H]; inversion H; subst.
    + destruct (IH _ eq_refl) as [K2 [Heq HK2] ].
      exists K2. split.
      * assumption.
      * eapply rst1n_trans; [left; eassumption | assumption].
    + destruct (IH _ eq_refl) as [K2 [Heq HK2] ].
      exists K2. split.
      * assumption.
      * eapply rst1n_trans; [right; eassumption | assumption].
Qed.

Lemma kinding_list_form : forall Gamma Ts K,
  <[[ Gamma |-- {TyList Ts} \in K ]]> ->
  K ===ki <{| L * |}> ->
  Forall (fun T => <[[ Gamma |-- T \in * ]]>) Ts.
Proof.
  intros Gamma Ts K H.
  remember <{{ {TyList Ts} }}> as Ty0.
  generalize dependent HeqTy0.
  induction H; try discriminate; intros HeqTy0 HK.
  - apply IHkinding.
    + assumption.
    + eapply clos_rst1n_trans; eassumption.
  - inversion HeqTy0. subst Ts0.
    eapply kieq_list_form in HK; try reflexivity.
    destruct HK as [K' [ HKiL HK ] ].
    inversion HKiL. subst K'.
    eapply Forall_impl; try eassumption.
    intros T HT. simpl in HT. eapply K_Conv; try eassumption.
    apply WfK_Star.
Qed.

Lemma pop_tm_lookup : forall Gamma T' v,
  <[ Gamma |-- v \in T' ]> ->
  (forall x S, tm_lookup (Gamma ,: T') x = Some S ->
   <[ Gamma |-- {scons v TmVar x} \in {subst_Ty TyVar (scons v TmVar) S} ]>) /\
  (forall X K, ty_lookup (Gamma ,: T') X = Some K ->
   <[[ Gamma |-- {TyVar X} \in {subst_Ki TyVar (scons v TmVar) K} ]]>).
Proof.
  intros Gamma T' v Hv. split.
  - intros [|x] S H.
    + inversion H. asolve.
    + simpl in H. rewrite tm_lookup_tmshift in H.
      destruct (tm_lookup Gamma x) eqn:E; inversion H. asolve. apply T_Var. assumption.
  - intros X K H. simpl in H. rewrite ty_lookup_tmshift in H.
    destruct (ty_lookup Gamma X) eqn:E; inversion H. asolve. apply K_Var. assumption.
Qed.

Lemma pop_subst_tm_kinding : forall T' Gamma S v,
  <[[ Gamma ,: T' |-- S \in * ]]> ->
  <[ Gamma |-- v \in T' ]> ->
  <[[ Gamma |-- {ty_tm_betared S v} \in * ]]>.
Proof.
  intros. apply pop_tm_lookup in H0 as [H1 H2].
  unfold ty_tm_betared. change <{| * |}> with (subst_Ki TyVar (scons v TmVar) <{| * |}>).
  eapply subst_kinding; eassumption.
Qed.

Lemma pop_subst_tm_typing : forall T' Gamma t S v,
  <[ Gamma ,: T' |-- t \in S ]> ->
  <[ Gamma |-- v \in T' ]> ->
  <[ Gamma |-- {tm_tm_betared t v} \in {ty_tm_betared S v} ]>.
Proof.
  intros. apply pop_tm_lookup in H0 as [H1 H2].
  unfold tm_tm_betared, ty_tm_betared.
  eapply subst_typing; eassumption.
Qed.

(* the lookup conditions of subst_wf_kind_kinding_typing for substituting S for the newest type variable *)
Lemma pop_ty_lookup : forall Gamma K S,
  <[[ Gamma |-- S \in K ]]> ->
  (forall x T, tm_lookup (Gamma ,:: K) x = Some T ->
   <[ Gamma |-- {TmVar x} \in {subst_Ty (scons S TyVar) TmVar T} ]>) /\
  (forall X J, ty_lookup (Gamma ,:: K) X = Some J ->
   <[[ Gamma |-- {scons S TyVar X} \in {subst_Ki (scons S TyVar) TmVar J} ]]>).
Proof.
  intros Gamma K S HS. split.
  - intros x T H. simpl in H. rewrite tm_lookup_tyshift in H.
    destruct (tm_lookup Gamma x) eqn:E; inversion H. asolve. apply T_Var. assumption.
  - intros [|X] J H.
    + inversion H. asolve.
    + simpl in H. rewrite ty_lookup_tyshift in H.
      destruct (ty_lookup Gamma X) eqn:E; inversion H. asolve. apply K_Var. assumption.
Qed.

Lemma pop_subst_ty_kinding : forall K Gamma T S,
  <[[ Gamma ,:: K |-- T \in * ]]> ->
  <[[ Gamma |-- S \in K ]]> ->
  <[[ Gamma |-- {ty_ty_betared T S} \in * ]]>.
Proof.
  intros. apply pop_ty_lookup in H0 as [H1 H2].
  unfold ty_ty_betared. change <{| * |}> with (subst_Ki (scons S TyVar) TmVar <{| * |}>).
  eapply subst_kinding; eassumption.
Qed.

Lemma pop_subst_ty_typing : forall K Gamma t T S,
  <[ Gamma ,:: K |-- t \in T ]> ->
  <[[ Gamma |-- S \in K ]]> ->
  <[ Gamma |-- {tm_ty_betared t S} \in {ty_ty_betared T S} ]>.
Proof.
  intros. apply pop_ty_lookup in H0 as [H1 H2].
  unfold tm_ty_betared, ty_ty_betared.
  eapply subst_typing; eassumption.
Qed.

(* Regularity *)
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
    subst S'. eapply pop_subst_tm_kinding; eassumption.
  - subst GammaS. eapply K_All.
    + assumption.
    + reflexivity.
    + apply IHtyping. apply WfC_Ty; assumption.
  - pose proof (IHtyping HW) as HK.
    apply kinding_all_form in HK as [HKK HKT].
    subst T'. eapply pop_subst_ty_kinding; eassumption.
  - assumption.
  - apply K_Prod. apply K_List.
    eapply Forall2_Forall_r; try eassumption.
    intros x y [_ IH]. apply IH. assumption.
  - pose proof (IHtyping HW) as HK.
    apply kinding_prod_form in HK.
    apply kinding_list_form in HK; [ | apply rst1n_refl].
    eapply Forall_nth_error in HK; eassumption.
  - assumption.
  - subst GammaS S'. eapply pop_subst_tm_kinding; eassumption.
  - apply K_Unit.
Qed.

(* confluence *)
Lemma up_Tm_Tm_tmpar : forall sigma_Tm sigma_Tm',
  (forall n, (sigma_Tm n) ==>tm (sigma_Tm' n)) ->
  forall n, (up_Tm_Tm sigma_Tm n) ==>tm (up_Tm_Tm sigma_Tm' n).
Proof.
  intros. destruct n.
  - constructor.
  - apply ren_tmpar. apply H.
Qed.

Lemma up_Ty_Tm_tmpar : forall sigma_Tm sigma_Tm',
  (forall n, (sigma_Tm n) ==>tm (sigma_Tm' n)) ->
  forall n, (up_Ty_Tm sigma_Tm n) ==>tm (up_Ty_Tm sigma_Tm' n).
Proof.
  intros. apply ren_tmpar. apply H.
Qed.

Lemma up_Tm_Ty_typar : forall sigma_Ty sigma_Ty',
  (forall n, (sigma_Ty n) ==>ty (sigma_Ty' n)) ->
  forall n, (up_Tm_Ty sigma_Ty n) ==>ty (up_Tm_Ty sigma_Ty' n).
Proof.
  intros. apply ren_typar. apply H.
Qed.

Lemma up_Ty_Ty_typar : forall sigma_Ty sigma_Ty',
  (forall n, (sigma_Ty n) ==>ty (sigma_Ty' n)) ->
  forall n, (up_Ty_Ty sigma_Ty n) ==>ty (up_Ty_Ty sigma_Ty' n).
Proof.
  intros. destruct n.
  - constructor.
  - apply ren_typar. apply H.
Qed.

Lemma subst_par_lemma :
  (forall t t',
   t ==>tm t' ->
   forall sigma_Ty sigma_Ty' sigma_Tm sigma_Tm',
   (forall n, (sigma_Ty n) ==>ty (sigma_Ty' n)) ->
   (forall n, (sigma_Tm n) ==>tm (sigma_Tm' n)) ->
   subst_Tm sigma_Ty sigma_Tm t ==>tm subst_Tm sigma_Ty' sigma_Tm' t')
  /\
  (forall T T',
   T ==>ty T' ->
   forall sigma_Ty sigma_Ty' sigma_Tm sigma_Tm',
   (forall n, (sigma_Ty n) ==>ty (sigma_Ty' n)) ->
   (forall n, (sigma_Tm n) ==>tm (sigma_Tm' n)) ->
   subst_Ty sigma_Ty sigma_Tm T ==>ty subst_Ty sigma_Ty' sigma_Tm' T')
  /\
  (forall K K',
   K ==>ki K' ->
   forall sigma_Ty sigma_Ty' sigma_Tm sigma_Tm',
   (forall n, (sigma_Ty n) ==>ty (sigma_Ty' n)) ->
   (forall n, (sigma_Tm n) ==>tm (sigma_Tm' n)) ->
   subst_Ki sigma_Ty sigma_Tm K ==>ki subst_Ki sigma_Ty' sigma_Tm' K').
Proof.
  apply tm_ty_ki_par_mutind2; intros; simpl.
  - apply H0.
  - constructor.
  - constructor.
    + apply H; assumption.
    + apply H0.
      * apply up_Tm_Ty_typar. assumption.
      * apply up_Tm_Tm_tmpar. assumption.
  - constructor.
    + apply H; assumption.
    + apply H0; assumption.
  - eapply TMPAR_LamApp.
    + apply H.
      * apply up_Tm_Ty_typar. eassumption.
      * apply up_Tm_Tm_tmpar. eassumption.
    + apply H0; eassumption.
    + subst t'. apply subst_tm_tm_betared.
  - constructor.
    + apply H; assumption.
    + apply H0.
      * apply up_Ty_Ty_typar. assumption.
      * apply up_Ty_Tm_tmpar. assumption.
  - constructor.
    + apply H; assumption.
    + apply H0; assumption.
  - eapply TMPAR_TypeLamApp.
    + apply H.
      * apply up_Ty_Ty_typar. eassumption.
      * apply up_Ty_Tm_tmpar. eassumption.
    + apply H0; eassumption.
    + subst t'. apply subst_tm_ty_betared.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH; assumption.
  - constructor. apply H0; assumption.
  - eapply TMPAR_ProdElimIntro.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH; eassumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - constructor. apply H0; assumption.
  - constructor.
    + apply H0; assumption.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH; assumption.
  - eapply TMPAR_SumElimIntro.
    + apply H0; assumption.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH; eassumption.
    + rewrite nth_error_map. rewrite Hi. reflexivity.
  - apply H.
  - constructor.
  - constructor.
    + apply H; assumption.
    + apply H0.
      * apply up_Tm_Ty_typar. assumption.
      * apply up_Tm_Tm_tmpar. assumption.
  - constructor.
    + apply H; assumption.
    + apply H0.
      * apply up_Tm_Ty_typar. assumption.
      * apply up_Tm_Tm_tmpar. assumption.
  - constructor.
    + apply H; assumption.
    + apply H0; assumption.
  - eapply TYPAR_LamApp.
    + apply H.
      * apply up_Tm_Ty_typar. eassumption.
      * apply up_Tm_Tm_tmpar. eassumption.
    + apply H0; eassumption.
    + subst S. apply subst_ty_tm_betared.
  - constructor.
    + apply H; assumption.
    + apply H0.
      * apply up_Ty_Ty_typar. assumption.
      * apply up_Ty_Tm_tmpar. assumption.
  - constructor.
    + apply H; assumption.
    + apply H0.
      * apply up_Ty_Ty_typar. assumption.
      * apply up_Ty_Tm_tmpar. assumption.
  - constructor.
    + apply H; assumption.
    + apply H0; assumption.
  - eapply TYPAR_TypeLamApp.
    + apply H.
      * apply up_Ty_Ty_typar. eassumption.
      * apply up_Ty_Tm_tmpar. eassumption.
    + apply H0; eassumption.
    + subst S. apply subst_ty_ty_betared.
  - constructor.
    eapply Forall2_map_lr; try eassumption.
    intros x y [_ IH]. apply IH; assumption.
  - constructor.
    + apply H; assumption.
    + apply H0; assumption.
  - subst S. eapply TYPAR_ListAppList.
    + apply H; eassumption.
    + eapply Forall2_map_lr; try eassumption.
      intros x y [_ IH]. apply IH; eassumption.
    + simpl. repeat (rewrite map_map). reflexivity.
  - constructor. apply H; assumption.
  - constructor. apply H; assumption.
  - constructor.
  - constructor.
    + apply H; assumption.
    + apply H0.
      * apply up_Tm_Ty_typar. assumption.
      * apply up_Tm_Tm_tmpar. assumption.
  - constructor.
    + apply H; assumption.
    + apply H0.
      * apply up_Ty_Ty_typar. assumption.
      * apply up_Ty_Tm_tmpar. assumption.
  - constructor. apply H; assumption.
Qed.

Definition tm_subst_par_lemma := proj1 subst_par_lemma.
Definition ty_subst_par_lemma := proj1 (proj2 subst_par_lemma).

Lemma tmtmbetared_tmpar_lemma :
  forall t1 t2 t1' t2',
    (t1 ==>tm t1') ->
    (t2 ==>tm t2') ->
    tm_tm_betared t1 t2 ==>tm tm_tm_betared t1' t2'.
Proof.
  intros. unfold tm_tm_betared. apply tm_subst_par_lemma.
  - assumption.
  - intros n. constructor.
  - intros [|n]; asolve. constructor.
Qed.

Lemma tmtybetared_tmpar_lemma :
  forall t1 T2 t1' T2',
    (t1 ==>tm t1') ->
    (T2 ==>ty T2') ->
    tm_ty_betared t1 T2 ==>tm tm_ty_betared t1' T2'.
Proof.
  intros. unfold tm_ty_betared. apply tm_subst_par_lemma.
  - assumption.
  - intros [|n]; asolve. constructor.
  - intros n. constructor.
Qed.

Lemma tytmbetared_typar_lemma :
  forall T1 T1' t2 t2',
    (T1 ==>ty T1') ->
    (t2 ==>tm t2') ->
    ty_tm_betared T1 t2 ==>ty ty_tm_betared T1' t2'.
Proof.
  intros. unfold ty_tm_betared. apply ty_subst_par_lemma.
  - assumption.
  - intros n. constructor.
  - intros [|n]; asolve. constructor.
Qed.

Lemma tytybetared_typar_lemma :
  forall T1 T1' T2 T2',
    (T1 ==>ty T1') ->
    (T2 ==>ty T2') ->
    ty_ty_betared T1 T2 ==>ty ty_ty_betared T1' T2'.
Proof.
  intros. unfold ty_ty_betared. apply ty_subst_par_lemma.
  - assumption.
  - intros [|n]; asolve. constructor.
  - intros n. constructor.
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
   exists T4, (T2 ==>ty T4) /\ (T3 ==>ty T4))
  /\
  (forall K1 K2,
   K1 ==>ki K2 ->
   forall K3, K1 ==>ki K3 ->
   exists K4, (K2 ==>ki K4) /\ (K3 ==>ki K4)).
Proof.
  apply tm_ty_ki_par_mutind2.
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
      exists (tm_tm_betared V1 V2). split.
      * apply tmtmbetared_tmpar_lemma; assumption.
      * apply tmtmbetared_tmpar_lemma; assumption.
  - intros K1 K1' t2 t2' HK IHK Ht IHt t3 HU.
    inversion HU; subst.
    apply IHK in H1 as [VK [IHK1 IHK2] ].
    apply IHt in H3 as [Vt [IHt1 IHt2] ].
    exists <{ \::VK, Vt }>. split; constructor; assumption.
  - intros t1 t1' T2 T2' Ht1 IHt1 HT IHT t3 HU.
    inversion HU; subst.
    + apply IHt1 in H1 as [V1 [IH11 IH12] ].
      apply IHT in H3 as [V2 [IH21 IH22] ].
      exists <{ V1 [V2] }>. split; constructor; assumption.
    + inversion Ht1. subst.
      assert (HT1' : <{ \::K, t0 }> ==>tm <{ \::K, t1'0 }>).
      { constructor.
        - apply kipar_refl.
        - assumption. }
      apply IHt1 in HT1' as [V1 [IH11 IH12] ].
      apply IHT in H2 as [V2 [IH21 IH22] ].
      inversion IH11. subst V1. inversion IH12. subst.
      exists (tm_ty_betared t2'0 V2). split.
      * eapply TMPAR_TypeLamApp; try reflexivity; assumption.
      * apply tmtybetared_tmpar_lemma; assumption.
  - intros K t1 t1' T2 T2' t' Ht1 IHt1 HT IHT Heq t3 HU.
    subst t'. inversion HU; subst.
    + inversion H1; subst.
      apply IHt1 in H5 as [V1 [IH11 IH12] ].
      apply IHT in H3 as [V2 [IH21 IH22] ].
      exists (tm_ty_betared V1 V2). split.
      * apply tmtybetared_tmpar_lemma; assumption.
      * eapply TMPAR_TypeLamApp; try reflexivity; assumption.
    + apply IHt1 in H2 as [V1 [IH11 IH12] ].
      apply IHT in H4 as [V2 [IH21 IH22] ].
      exists (tm_ty_betared V1 V2). split.
      * apply tmtybetared_tmpar_lemma; assumption.
      * apply tmtybetared_tmpar_lemma; assumption.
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
      exists (ty_tm_betared V1 Vt). split.
      * apply tytmbetared_typar_lemma; assumption.
      * apply tytmbetared_typar_lemma; assumption.
  - intros K1 K1' T2 T2' HK IHK HT IHT T3 HU.
    inversion HU; subst.
    apply IHK in H1 as [VK [IHK1 IHK2] ].
    apply IHT in H3 as [VT [IHT1 IHT2] ].
    exists <{{ -/::VK, VT }}>. split; constructor; assumption.
  - intros K1 K1' T2 T2' HK IHK HT IHT T3 HU.
    inversion HU; subst.
    apply IHK in H1 as [VK [IHK1 IHK2] ].
    apply IHT in H3 as [VT [IHT1 IHT2] ].
    exists <{{ \::VK, VT }}>. split; constructor; assumption.
  - intros T1 T1' T2 T2' HT1 IHT1 HT2 IHT2 T3 HU.
    inversion HU; subst.
    + apply IHT1 in H1 as [V1 [IH11 IH12] ].
      apply IHT2 in H3 as [V2 [IH21 IH22] ].
      exists <{{ V1 [V2] }}>. split; constructor; assumption.
    + assert (HT1' : <{{ \::K, T0 }}> ==>ty <{{ \::K, T1'0 }}>).
      { constructor.
        - apply kipar_refl.
        - assumption. }
      apply IHT1 in HT1' as [V1 [IH11 IH12] ].
      inversion HT1; subst.
      inversion IH11; subst.
      inversion IH12; subst.
      apply IHT2 in H2 as [V2 [IH21 IH22] ].
      exists (ty_ty_betared T2'2 V2). split.
      * eapply TYPAR_TypeLamApp; [eassumption | eassumption | reflexivity].
      * apply tytybetared_typar_lemma; assumption.
  - intros K T1 T1' T2 T2' S HT1 IHT1 HT2 IHT2 Heq T3 HU.
    subst S. inversion HU; subst.
    + inversion H1; subst.
      apply IHT1 in H5 as [V1 [IH11 IH12] ].
      apply IHT2 in H3 as [V2 [IH21 IH22] ].
      exists (ty_ty_betared V1 V2). split.
      * apply tytybetared_typar_lemma; assumption.
      * eapply TYPAR_TypeLamApp; [eassumption | eassumption | reflexivity].
    + apply IHT1 in H2 as [V1 [IH11 IH12] ].
      apply IHT2 in H4 as [V2 [IH21 IH22] ].
      exists (ty_ty_betared V1 V2). split.
      * apply tytybetared_typar_lemma; assumption.
      * apply tytybetared_typar_lemma; assumption.
  - intros Ts Ts' HF T3 HU.
    inversion HU; subst.
    destruct (typar_Forall2_diamond _ _ _ HF H0) as [Ws [HWs1 HWs2] ].
    exists <{{ {TyList Ws} }}>. split; constructor; assumption.
  - intros T1 T1' T2 T2' HT1 IHT1 HT2 IHT2 T3 HU.
    inversion HU; subst.
    + apply IHT1 in H1 as [V1 [IH11 IH12] ].
      apply IHT2 in H3 as [V2 [IH21 IH22] ].
      exists <{{ V1 ⟦V2⟧ }}>. split; apply TYPAR_ListApp; assumption.
    + rename T1'0 into U1, Ts' into Us.
      apply IHT1 in H1 as [V1 [IH11 IH12] ].
      apply TYPAR_List in H2.
      apply IHT2 in H2 as [V2 [IH21 IH22] ].
      inversion HT2; subst. rename Ts' into Ws.
      inversion IH22; subst. rename Ts' into Vs.
      inversion IH21; subst.
      exists <{{ {TyList (map (TyTApp V1) Vs)} }}>. split.
      * eapply TYPAR_ListAppList; [eassumption | eassumption | reflexivity].
      * apply TYPAR_List. eapply Forall2_map_lr; [eassumption | ].
        intros U V HUV. apply TYPAR_TypeApp; assumption.
  - intros T1 T1' Ts Ts' S HT1 IHT1 HF Heq T3 HU.
    subst S. inversion HU; subst.
    + rename T1'0 into U1.
      inversion H3; subst. rename Ts'0 into Us.
      apply IHT1 in H1 as [V1 [IH11 IH12] ].
      destruct (typar_Forall2_diamond _ _ _ HF H0) as [Vs [HVs1 HVs2] ].
      exists <{{ {TyList (map (TyTApp V1) Vs)} }}>. split.
      * apply TYPAR_List. eapply Forall2_map_lr; [eassumption | ].
        intros U V HUV. apply TYPAR_TypeApp; assumption.
      * eapply TYPAR_ListAppList; [eassumption | eassumption | reflexivity].
    + rename T1'0 into U1, Ts'0 into Us.
      apply IHT1 in H1 as [V1 [IH11 IH12] ].
      destruct (typar_Forall2_diamond _ _ _ HF H2) as [Vs [HVs1 HVs2] ].
      exists <{{ {TyList (map (TyTApp V1) Vs)} }}>. split;
      apply TYPAR_List; eapply Forall2_map_lr; try eassumption;
      intros U V HUV; apply TYPAR_TypeApp; assumption.
  - intros T1 T1' HT1 IHT1 T3 HU.
    inversion HU; subst.
    apply IHT1 in H0 as [V [IH1 IH2] ].
    exists <{{ Prod V }}>. split; constructor; assumption.
  - intros T1 T1' HT1 IHT1 T3 HU.
    inversion HU; subst.
    apply IHT1 in H0 as [V [IH1 IH2] ].
    exists <{{ Sum V }}>. split; constructor; assumption.
  - intros. inversion H.
    exists <{| * |}>. split; constructor.
  - intros T1 K2 T1' K2' HT IHT HK IHK K3 HU.
    inversion HU; subst.
    apply IHT in H1 as [VT [IHT1 IHT2] ].
    apply IHK in H3 as [VK [IHK1 IHK2] ].
    exists <{| Pi VT, VK |}>. split; constructor; assumption.
  - intros K1 K1' K2 K2' HK1 IHK1 HK2 IHK2 K3 HU.
    inversion HU; subst.
    apply IHK1 in H1 as [V1 [IH11 IH12] ].
    apply IHK2 in H3 as [V2 [IH21 IH22] ].
    exists <{| Pi :: V1, V2 |}>. split; constructor; assumption.
  - intros K1 K1' HK1 IHK1 K3 HU.
    inversion HU; subst.
    apply IHK1 in H0 as [V [IH1 IH2] ].
    exists <{| L V |}>. split; constructor; assumption.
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
  - destruct (proj1 (proj2 confluence_single) T1 T2 H Tf HU) as [V' [HV'1 HV'2] ].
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

(* normal form lemma for TyPi inversion *)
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
    + exists T1'', T2''. repeat split; try assumption.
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

(* normal form lemma for TyForall inversion *)
Lemma typar_preserves_form_all :
  forall K1 T2 T,
  <{{ -/::K1,T2 }}> ==>*ty T ->
  exists K1' T2',
  T = <{{ -/::K1',T2' }}> /\ (K1 ==>*ki K1') /\ (T2 ==>*ty T2').
Proof.
  intros. remember <{{ -/::K1,T2 }}> as S.
  generalize dependent HeqS. generalize dependent T2. generalize dependent K1.
  induction H; intros.
  - exists K1, T2; repeat split; try assumption; apply rt1n_refl.
  - rewrite HeqS in H. inversion H; subst.
    edestruct IHclos_refl_trans_1n as [K1'' [T2'' [HT3 [HK1 HT2] ] ] ].
    + reflexivity.
    + exists K1'', T2''. repeat split; try assumption.
      * econstructor; eassumption.
      * econstructor; eassumption.
Qed.

Lemma invert_tyeq_all :
  forall K1 T1 K2 T2,
  <{{ -/::K1,T1 }}> ===ty <{{ -/::K2,T2 }}> ->
  (K1 ===ki K2) /\ (T1 ===ty T2).
Proof.
  intros. apply tyeq_implies_confluence in H as [U [H1 H2] ].
  apply typar_preserves_form_all in H1 as [UK [UT [HU [H11 H12] ] ] ].
  apply typar_preserves_form_all in H2 as [VK [VT [HV [H21 H22] ] ] ].
  subst U. inversion HV. subst VK VT. clear HV. split.
  - eapply clos_rst1n_trans; [ | apply clos_rst1n_sym ];
    apply clos_rst_rst1n, clos_rt_clos_rst, clos_rt1n_rt; eassumption.
  - eapply clos_rst1n_trans; [ | apply clos_rst1n_sym ];
    apply clos_rst_rst1n, clos_rt_clos_rst, clos_rt1n_rt; eassumption.
Qed.

(* normal form lemma for Prod and Sum inversion *)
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

Lemma typar_preserves_form_list :
  forall Ts T,
  <{{ {TyList Ts} }}> ==>*ty T ->
  exists Ts',
  T = <{{ {TyList Ts'} }}> /\ Forall2 (clos_refl_trans_1n Ty ty_par) Ts Ts'.
Proof.
  intros. remember <{{ {TyList Ts} }}> as S.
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

Lemma typar_preserves_form_prod :
  forall T1 T,
  <{{ Prod T1 }}> ==>*ty T ->
  exists T1',
  T = <{{ Prod T1' }}> /\ (T1 ==>*ty T1').
Proof.
  intros. remember <{{ Prod T1 }}> as S.
  generalize dependent HeqS. generalize dependent T1.
  induction H; intros.
  - exists T1. split.
    + assumption.
    + apply rt1n_refl.
  - rewrite HeqS in H. inversion H; subst.
    edestruct IHclos_refl_trans_1n as [T1'' [HT HT1] ].
    + reflexivity.
    + exists T1''. split.
      * assumption.
      * econstructor; eassumption.
Qed.

Lemma invert_tyeq_prod :
  forall Ss Ts,
  <{{ Prod {TyList Ss} }}> ===ty <{{ Prod {TyList Ts} }}> ->
  Forall2 ty_eq Ss Ts.
Proof.
  intros. apply tyeq_implies_confluence in H as [U [H1 H2] ].
  apply typar_preserves_form_prod in H1 as [U1 [HU H1'] ].
  apply typar_preserves_form_prod in H2 as [V1 [HV H2'] ].
  subst U. inversion HV. subst V1. clear HV.
  apply typar_preserves_form_list in H1' as [Us [HU1 H1''] ].
  apply typar_preserves_form_list in H2' as [Vs [HV1 H2''] ].
  subst U1. inversion HV1. subst Vs. clear HV1.
  eapply Forall2_typar_tyeq; eassumption.
Qed.

Lemma typar_preserves_form_sum :
  forall T1 T,
  <{{ Sum T1 }}> ==>*ty T ->
  exists T1',
  T = <{{ Sum T1' }}> /\ (T1 ==>*ty T1').
Proof.
  intros. remember <{{ Sum T1 }}> as S.
  generalize dependent HeqS. generalize dependent T1.
  induction H; intros.
  - exists T1. split.
    + assumption.
    + apply rt1n_refl.
  - rewrite HeqS in H. inversion H; subst.
    edestruct IHclos_refl_trans_1n as [T1'' [HT HT1] ].
    + reflexivity.
    + exists T1''. split.
      * assumption.
      * econstructor; eassumption.
Qed.

Lemma invert_tyeq_sum :
  forall Ss Ts,
  <{{ Sum {TyList Ss} }}> ===ty <{{ Sum {TyList Ts} }}> ->
  Forall2 ty_eq Ss Ts.
Proof.
  intros. apply tyeq_implies_confluence in H as [U [H1 H2] ].
  apply typar_preserves_form_sum in H1 as [U1 [HU H1'] ].
  apply typar_preserves_form_sum in H2 as [V1 [HV H2'] ].
  subst U. inversion HV. subst V1. clear HV.
  apply typar_preserves_form_list in H1' as [Us [HU1 H1''] ].
  apply typar_preserves_form_list in H2' as [Vs [HV1 H2''] ].
  subst U1. inversion HV1. subst Vs. clear HV1.
  eapply Forall2_typar_tyeq; eassumption.
Qed.

(* replacing one context entry with a convertible type *)
Lemma context_conv_cons_kinding : forall Gamma T S S' K,
  <[[ Gamma |-- S \in * ]]> ->
  S ===ty S' ->
  <[[ Gamma ,: S |-- T \in K ]]> ->
  <[[ Gamma ,: S' |-- T \in K ]]>.
Proof.
  intros.
  replace T with (subst_Ty TyVar TmVar T) by (apply instId'_Ty).
  replace K with (subst_Ki TyVar TmVar K) by (apply instId'_Ki).
  eapply subst_kinding.
  - eassumption.
  - intros x S0 Hx. rewrite instId'_Ty.
    destruct x as [|x'].
    + inversion Hx.
      eapply T_Conv.
      * apply T_Var. reflexivity.
      * apply ren_tyeq. apply clos_rst1n_sym. assumption.
      * eapply weaken_tm_ren_kinding.
        { eassumption. }
        { reflexivity. }
    + apply T_Var. assumption.
  - intros X J HX. rewrite instId'_Ki.
    apply K_Var. assumption.
Qed.

(* replacing one context entry with a convertible kind *)
Lemma context_conv_cons_ty_kinding : forall Gamma T K K' J,
  <[| Gamma |-- K |]> ->
  K ===ki K' ->
  <[[ Gamma ,:: K |-- T \in J ]]> ->
  <[[ Gamma ,:: K' |-- T \in J ]]>.
Proof.
  intros.
  replace T with (subst_Ty TyVar TmVar T) by (apply instId'_Ty).
  replace J with (subst_Ki TyVar TmVar J) by (apply instId'_Ki).
  eapply subst_kinding.
  - eassumption.
  - intros x S0 Hx. rewrite instId'_Ty.
    apply T_Var. assumption.
  - intros X J0 HX. rewrite instId'_Ki.
    destruct X as [|X'].
    + inversion HX.
      eapply K_Conv.
      * apply K_Var. reflexivity.
      * apply ren_kieq. apply clos_rst1n_sym. assumption.
      * apply weaken_ty_ren_wf_kind. assumption.
    + apply K_Var. assumption.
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

Lemma invert_typing_tabs :
  forall Gamma K1 t1 T,
  <[ Gamma |-- \::K1, t1 \in T ]> ->
  forall K2 T2,
  T ===ty <{{ -/::K2,T2 }}> ->
  <[[ Gamma |-- -/::K2,T2 \in * ]]> ->
  (K1 ===ki K2) /\ <[| Gamma |-- K1 |]> /\
  <[ Gamma ,:: K1 |-- t1 \in T2 ]>.
Proof.
  intros Gamma K1 t1 T H.
  remember <{ \::K1,t1 }> as t.
  generalize dependent Heqt.
  induction H; try discriminate; intros Heqt K2 T2 Heq Hall.
  - inversion Heqt; subst.
    apply invert_tyeq_all in Heq as [HL HR].
    apply kinding_all_form in Hall as [HallK HallT].
    repeat split.
    + assumption.
    + assumption.
    + eapply T_Conv.
      * eassumption.
      * assumption.
      * eapply context_conv_cons_ty_kinding.
        { eassumption. }
        { apply clos_rst1n_sym. assumption. }
        { eassumption. }
  - apply IHtyping.
    + assumption.
    + eapply clos_rst1n_trans; eassumption.
    + assumption.
Qed.

Lemma invert_typing_tuple :
  forall Gamma ts T,
  <[ Gamma |-- tuple ts \in T ]> ->
  forall Ts,
  T ===ty <{{ Prod {TyList Ts} }}> ->
  <[[ Gamma |-- Prod {TyList Ts} \in * ]]> ->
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
    apply kinding_list_form in Hall; [ | apply rst1n_refl].
    eapply Forall2_trans.
    + eassumption.
    + apply Forall2_Forall_r_and; eassumption.
    + intros t T1 T2 Ht [HT HK]. eapply T_Conv; eassumption.
Qed.

Lemma invert_typing_inj :
  forall Gamma i v T,
  <[ Gamma |-- inj i v \in T ]> ->
  forall Ts,
  T ===ty <{{ Sum {TyList Ts} }}> ->
  <[[ Gamma |-- Sum {TyList Ts} \in * ]]> ->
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
    apply kinding_list_form in Hall; [ | apply rst1n_refl].
    destruct (Forall2_nth_error_l _ _ _ _ _ _ _ Heq H0) as [Ti' [HTi' HT] ].
    exists Ti'. split.
    + assumption.
    + eapply T_Conv.
      * eassumption.
      * assumption.
      * eapply Forall_nth_error in Hall; eassumption. 
Qed.

Lemma eval_implies_tmpar : forall t t', t --> t' -> t ==>tm t'.
Proof.
  intros t t' H. induction H.
  - eapply TMPAR_LamApp; try apply tmpar_refl. reflexivity.
  - constructor; [assumption | apply tmpar_refl].
  - constructor; [apply tmpar_refl | assumption].
  - eapply TMPAR_TypeLamApp; try apply tmpar_refl; try apply typar_refl. reflexivity.
  - constructor; [assumption | apply typar_refl].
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
  - constructor.
    + apply tmpar_refl.
    + apply Forall2_app.
      * apply Forall2_refl. apply tmpar_refl.
      * constructor.
        { assumption. }
        { apply Forall2_refl. apply tmpar_refl. }
Qed.

(* preservation *)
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
      * eapply pop_subst_tm_typing.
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
      * eapply pop_subst_tm_kinding.
        { pose proof (regularity _ _ _ H HW) as HallK.
          apply kinding_pi_form in HallK as [HKT HKS]. eassumption. }
        { assumption. }
  - inversion Hstep.
  - inversion Hstep; subst.
    + pose proof (regularity _ _ _ H HW) as Hall.
      eapply invert_typing_tabs in H as [HeqK [HwfK Ht] ].
      * eapply pop_subst_ty_typing.
        { eassumption. }
        { eapply K_Conv.
          - eassumption.
          - apply clos_rst1n_sym. eassumption.
          - assumption. }
      * apply rst1n_refl.
      * assumption.
    + eapply T_TApp.
      * apply IHtyping; assumption.
      * assumption.
      * reflexivity.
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
      eapply invert_typing_inj in Hall as [Ti [HTi Hv] ].
      * eapply T_App.
        { eapply H3; eassumption. }
        { eassumption. }
        { asolve. }
      * eassumption.
      * apply rst1n_refl.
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
      * eapply pop_subst_tm_kinding; eassumption.
    + eapply T_Case.
      * eassumption.
      * reflexivity.
      * eassumption.
      * rewrite <- H2. repeat (rewrite length_app). reflexivity.
      * intros j tj Tj Htj HTj.
        destruct (nth_error_replace _ _ ti _ _ _ _ Htj) as [Htj' | [Htj' Heq] ].
        { eapply H3; eassumption. }
        { subst tj. eapply H4; eassumption. }
      * reflexivity.
  - inversion Hstep.
Qed.

(* canonical forms (standard-form lemmas progress needs) *)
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

(* progress *)
Lemma typing_tuple_length :
  forall Gamma ts T,
  <[ Gamma |-- tuple ts \in T ]> ->
  forall Ts,
  T ===ty <{{ Prod {TyList Ts} }}> ->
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
  T ===ty <{{ Sum {TyList Ts} }}> ->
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
  - left. apply v_tyabs.
  - right. destruct (IHtyping HG) as [Hv1 | [t1' Hs1] ].
    + destruct Hv1;
      try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
      eexists. apply EV_TypeLamApp.
    + eexists. apply EV_TypeApp. eassumption.
  - apply IHtyping. assumption.
  - destruct (list_progress ts) as [Hvs | [vs [t [t' [ts' [Heq [Hvs Hs] ] ] ] ] ] ].
    + eapply Forall2_Forall_l; try eassumption.
      intros x y [_ IH]. apply IH. assumption.
    + left. apply v_tuple. assumption.
    + right. subst ts. eexists. apply EV_ProdIntro; eassumption.
  - right. destruct (IHtyping HG) as [Hv1 | [t1' Hs1] ].
    + destruct Hv1;
      try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
      destruct (nth_error ts i) as [v|] eqn:Hv.
      * eexists. eapply EV_ProdElimIntro; eassumption.
      * apply nth_error_None in Hv.
        pose proof (typing_tuple_length _ _ _ H Ts (rst1n_refl _ _ _)) as Hlen.
        rewrite Hlen in Hv.
        apply nth_error_None in Hv. rewrite H0 in Hv. discriminate Hv.
    + eexists. apply EV_ProdElim. eassumption.
  - destruct (IHtyping HG) as [Hv1 | [t1' Hs1] ].
    + left. apply v_inj. assumption.
    + right. eexists. apply EV_SumIntro. eassumption.
  - right. destruct (IHtyping HG) as [Hv1 | [t1' Hs1] ].
    + destruct Hv1;
      try discriminate (typing_canonical_forms_agree _ _ _ _ _ H eq_refl eq_refl).
      destruct (list_progress ts) as [Hvs | [vs [t [t' [ts' [Heq [Hvs Hs] ] ] ] ] ] ].
      * apply Forall_forall. intros t Hin.
        apply In_nth_error in Hin as [j Hj].
        destruct (nth_error Ts j) as [Tj|] eqn:HTj.
        { eapply H4; eassumption. }
        { apply nth_error_None in HTj. rewrite <- H2 in HTj.
          apply nth_error_None in HTj. rewrite Hj in HTj. discriminate HTj. }
      * destruct (nth_error ts i) as [t|] eqn:Ht.
        { eexists. eapply EV_SumElimIntro; eassumption. }
        { apply nth_error_None in Ht. rewrite H2 in Ht.
          apply nth_error_None in Ht.
          pose proof (typing_inj_index _ _ _ _ H Ts (rst1n_refl _ _ _)) as [Ti HTi].
          rewrite HTi in Ht. discriminate Ht. }
      * eexists. subst ts. apply EV_SumElimR.
        { apply v_inj. assumption. }
        { assumption. }
        { eassumption. }
    + eexists. apply EV_SumElimL. eassumption.
  - left. apply v_unit.
Qed.
