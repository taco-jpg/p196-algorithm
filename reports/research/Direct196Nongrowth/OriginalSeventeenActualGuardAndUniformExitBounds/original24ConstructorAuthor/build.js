function build(I) {
  const {H,U}=new Function(I.hashAndParser+";return{H,U};")();
  for (const x of Object.values(I.dependencies)) {
    const p=H.textPin(x.raw);
    for (const k of ["git_blob","bytes","sha256"])
      if(p[k]!==x.pin[k]) throw Error("Dependency pin "+k);
  }
  if(!I.dependencies.interfaceProvider.raw.includes(I.dependencies.specification.raw))
    throw Error("Interface specification must be literally retained");
  const manifest=JSON.parse(I.dependencies.interfaceManifest.raw);
  if(!manifest.files.some(x=>x.path==="P196/Direct196Nongrowth/SelectedSeedReturnBinding.lean"&&x.git_blob===I.dependencies.interfaceProvider.pin.git_blob))
    throw Error("Physical import authority");
  const source="import P196.Direct196Nongrowth.SelectedSeedReturnBinding\n\n"+
    "/-!\nSOURCE_ONLY_UNCOMPILED.\nConstruct only the original24 input record from an explicit current canonical\nrow and its exact five-coefficient prefix. The five earlier witnesses are\ncanonical representations of the literal actual196 times tau-5 through tau-1.\nThe supplied current digit function, width and r are retained definitionally.\n-/\n"+
    "set_option autoImplicit false\nset_option Elab.async false\n"+
    "namespace P196.Direct196Nongrowth.Original24FromCurrentPrefix\n"+
    "open Lychrel196 DecimalDigits FoldedDecimal\n"+
    "open Audit295.Original24GlobalInterface\n\n"+
    "theorem original24_inputs_of_current_prefix\n"+I.header+" := "+I.body+"\n\n"+
    "#print axioms original24_inputs_of_current_prefix\n"+
    "end P196.Direct196Nongrowth.Original24FromCurrentPrefix\n";
  const audit="import P196.Direct196Nongrowth.Original24FromCurrentPrefix\n\n"+
    "set_option autoImplicit false\nset_option Elab.async false\n"+
    "open Lychrel196 DecimalDigits FoldedDecimal\n"+
    "open Audit295.Original24GlobalInterface\n\n"+
    "example\n"+I.header+" := by\n"+
    "  exact P196.Direct196Nongrowth.Original24FromCurrentPrefix.original24_inputs_of_current_prefix\n"+
    "    tau L r d hd hL hr0 hr1 hcurrent\n\n"+
    "#print axioms P196.Direct196Nongrowth.Original24FromCurrentPrefix.original24_inputs_of_current_prefix\n";
  const metadata={
    schema:"p196-original24-current-prefix-constructor-v1",
    status:"SOURCE_ONLY_UNCOMPILED",
    module:"P196.Direct196Nongrowth.Original24FromCurrentPrefix",
    endpoint:"original24_inputs_of_current_prefix",arity:9,
    source:H.textPin(source),audit:H.textPin(audit),
    sameFields:["q.d = d","q.L = L","q.r = r"],
    previousTimes:["tau - 5","tau - 4","tau - 3","tau - 2","tau - 1"],
    providerApplications:10,providerArguments:25,auditArguments:9,
    import:"P196.Direct196Nongrowth.SelectedSeedReturnBinding",
    specification:I.dependencies.specification.pin,
    importSource:I.dependencies.interfaceProvider.pin,
    foundation:I.dependencies.foundation.pin,
    newArithmetic:0,independent:"PENDING",native:0,
    qualification:"Conditional constructor only. Explicit prefix and current width remain premises; earlier widths are existential canonical widths. No SeedSelected universal supplier, r=6 deduction, FutureGuardEntry or False result."
  };
  return {source,audit,metadata:JSON.stringify(metadata,null,2)+"\n"};
}