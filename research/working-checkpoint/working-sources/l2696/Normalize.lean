namespace PEqualNP.Outside.L_lib_2696.Base

theorem filter_classical {α : Type*} (s : Finset α) (p : α → Prop) (h : DecidablePred p) :
    @Finset.filter α p h s =
      @Finset.filter α p (fun x => Classical.propDecidable (p x)) s :=
  @Finset.filter_congr_decidable α s p h (fun x => Classical.propDecidable (p x))

theorem ite_classical {α : Sort*} (p : Prop) (d : Decidable p) (a b : α) :
    @ite α p d a b = @ite α p (Classical.propDecidable p) a b :=
  congrArg (fun d => @ite α p d a b) (Subsingleton.elim _ _)

end PEqualNP.Outside.L_lib_2696.Base
