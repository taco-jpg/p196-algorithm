function verifySourcePacket(I,H,P){
const checks=[],check=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail});
const src=I.source,aud=I.audit,decl=P.declarations(src),pub=decl.filter(x=>!x.private),examples=P.auditExamples(aud);
check("exact two declared imports",JSON.stringify([...src.matchAll(/^import (.+)$/gm)].map(x=>x[1]))===JSON.stringify(I.imports));
check("audit imports only current module",[...aud.matchAll(/^import (.+)$/gm)].map(x=>x[1]).join()===I.module);
check("namespace and standard options",src.includes("namespace "+I.module)&&src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false")&&src.includes("set_option maxRecDepth 100000")&&src.includes("set_option maxHeartbeats 4000000"));
check("no prohibited proof escape",!(/\b(?:sorry|admit|native_decide|axiom|unsafe)\b/.test(src)));
check("27 declarations/full two public endpoints",decl.length===27&&pub.length===2&&examples.length===2);
check("ordered public endpoint names",JSON.stringify(pub.map(x=>x.name))===JSON.stringify(I.endpoints));
const old=P.declarations(I.accepted_donor_source.content);
for(const donor of I.donors){
 const actual=decl.find(x=>x.name===donor.name),original=old.find(x=>x.name===donor.name);
 check("exact accepted private donor "+donor.name,!!actual&&!!original&&actual.private&&actual.whole===donor.body&&actual.whole===original.whole);
}
check("twenty unique donors",I.donors.length===20&&new Set(I.donors.map(x=>x.name)).size===20);
for(const [name,v] of Object.entries(I.providers)){
 const h=H(v.content);check("authenticated cached provider "+name,h.bytes===v.pin.bytes&&h.sha256===v.pin.sha256&&h.git_blob===v.pin.git_blob);
}
const types={},args={},raws={};
for(let i=0;i<pub.length;i++){
 const p=pub[i],a=examples[i],fqn=I.module+"."+p.name,actualArgs=P.explicitArguments(p.raw_type);
 check("literal full source/audit "+p.name,p.raw_type===a.raw_type);
 check("exact public callers "+p.name,JSON.stringify(actualArgs)===JSON.stringify(I.argument_order[i])&&JSON.stringify(actualArgs)===JSON.stringify(P.explicitArguments(a.raw_type)));
 check("audit applies exact endpoint and callers "+p.name,a.body.trim()==="by\n  exact "+fqn+" "+actualArgs.join(" "));
 check("matching source axiom command "+p.name,src.includes("#print axioms "+fqn));
 check("matching audit axiom command "+p.name,aud.includes("#print axioms "+fqn));
 types[fqn]=p.raw_type.trim();raws[fqn]=p.raw_type;args[fqn]=actualArgs.length;
}
check("source prints inside namespace",src.lastIndexOf("#print axioms")<src.lastIndexOf("end "+I.module));
check("no added external import",!src.includes("import P196.Actual196NongrowthAdjacency.FiveNineNineIncomingProfile"));

const first=pub[0],second=pub[1],compact=x=>x.replace(/\s+/g,"");
check("low-third guard stays positive-time width-five",first.raw_type.includes("(hk : 0 < k)")&&first.raw_type.includes("(hW : 5 ≤ W)"));
check("low-third statement is bounded",first.raw_type.includes("(h0 : columnSum d W 0 = 3)")&&first.raw_type.includes("(h1 : columnSum d W 1 = 11)")&&first.raw_type.includes("(h2 : columnSum d W 2 ≤ 6)")&&first.raw_type.trim().endsWith(": False"));
check("selected caller guards exact",second.raw_type.includes("(hk : 3 ≤ k)")&&second.raw_type.includes("(hW : 5 ≤ W)")&&second.raw_type.includes("(hab : a ≤ 1)")&&second.raw_type.includes("(hbb : b ≤ 1)"));
check("selected original family exact",second.raw_type.includes("(h0 : columnSum d W 0 = 14)")&&second.raw_type.includes("(h1 : columnSum d W 1 = 4+9*a)")&&second.raw_type.includes("(h2 : columnSum d W 2 = 3+9*b)"));
check("selected a-one is conclusion",second.raw_type.includes("a = 1 ∧ ∃ r : Nat → Nat,"));
check("no unsupported width-six conclusion",!second.raw_type.includes("6 ≤ W"));
for(let i=0;i<I.selected_history_fields.length;i++)check("complete SAME predecessor field "+i,compact(second.raw_type).includes(compact(I.selected_history_fields[i])));
check("eight predecessor fields",I.selected_history_fields.length===8);
check("low-third SAME predecessor call",first.body.includes("actual_predecessor k W d hk hcanon hW"));
check("Global applies on SAME canonical u",first.body.includes("(k-1) u L hu hp0")&&first.body.includes("have hcap := hglobal.1"));
check("growing floor reused on both actual reflected bits",first.body.includes("delayed_eight_seventeen_floor\n      (carry (columnSum u L) (L-1)) (carry (columnSum u L) (L-2)) hh1b hh2b"));
check("selected r comes from actual k-1",second.body.includes("actual_predecessor k W d (by omega) hcanon hW"));
check("conditional s is SAME r predecessor",second.body.includes("actual_predecessor (k-1) W r (by omega) hr hW"));
check("explicit conditional time transport",second.body.includes("have htime2 : (k-1)-1 = k-2 := by omega")&&second.body.includes("rw [htime2] at hs"));
check("conditional contradiction uses SAME s",second.body.includes("(k-2) W s (by omega) hs hW hs0 hs1 hs2low"));
check("both conditional clock cases retained",second.body.includes("by_cases hsng : carry (columnSum s N) N = 0")&&second.body.includes("growing_seven_two_impossible (columnSum s N) N has hN hsg"));
check("width equality orientation retains W",second.body.includes("have hWL : W = L")&&second.body.includes("subst hWL")&&second.body.includes("have hWN : W = N")&&second.body.includes("subst hWN"));
check("actual Lean4.19 subst RHS rule authenticated",I.providers.lean_subst.content.includes("if rhs'.isFVar then")&&I.providers.lean_subst.content.includes("substCore mvarId h (symm := true)"));
check("new scalar diagnostics separate",I.scalar_result.assignments===456&&I.scalar_result.antecedents===6&&I.scalar_result.failures.length===0&&I.scalar_result.native_acceptance===false);
const receipt=JSON.parse(I.providers.accepted_five_saved_receipt.content),accepted=receipt.accepted.find(x=>x.module===I.accepted_donor_module);
check("saved donor actual acceptance full two",receipt.checks_failed===0&&accepted?.explicit_imported_types===2&&accepted.source_sha256===I.accepted_donor_source.pin.sha256);
check("saved donor three PASS stages",accepted.stage_receipts.length===3&&accepted.stage_receipts.every(x=>x.status==="PASS"));
check("genuine original donor source review",JSON.parse(I.providers.genuine_five_review.content).status==="SOURCE_API_PASS_NATIVE_PENDING"&&JSON.parse(I.providers.genuine_five_review.content).source.sha256===I.accepted_donor_source.pin.sha256);
check("bounded occupancy and preserved existing comment",I.occupancy.comment_count===143&&I.occupancy.default_branch_results.every(x=>x===0)&&I.coordination.after.startsWith(I.coordination.before)&&I.coordination.readback===I.coordination.after);
check("no native/original/ref work",I.operations.native===0&&I.operations.original===0&&I.operations.binary===0&&I.operations.intake===0&&I.operations.old_scalar_census_reruns===0);
return {schema:"p196-source-author-static-check-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,full_public_types:types,full_expanded_types:types,raw_public_types:raws,raw_expanded_types:raws,explicit_argument_counts:args,native_acceptance:false,scalar_diagnostics_separate:I.scalar_result};
}

