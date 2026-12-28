
const {H,U,tree}=new Function(input.utilities+"return{H,U,tree};")(),pin=H.textPin;
const proof=new Function("input",input.proofFactory)(input.proofData);
const sourceParent=input.parent.source,auditParent=input.parent.audit,oldName=input.parent.endpoint,oldModule=input.parent.module;
if(pin(sourceParent).git_blob!==input.parent.pins.source.git_blob||pin(auditParent).git_blob!==input.parent.pins.audit.git_blob)throw Error("parent pair");
if(pin(input.supplier.source).git_blob!=="4d074a92bc0ef718e8a1d958c028fbea37d5e43c"||pin(input.supplier.audit).git_blob!=="e244d079c6601a7a072e940a45e49cf14047c932")throw Error("supplier pair");
if(pin(input.donor.source).git_blob!=="307cbe2b8e027905b202dcdb8d17ce222cabdf32"||!input.donor.source.includes(input.helpers)||!input.donor.source.includes(input.setup))throw Error("literal donor");
const module="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourThreeOlderFollowing",endpoint="actual196_older_third_seventeen_one_five_two_seven_four_three_older_following";
const old=U.signature(sourceParent,oldName),c=input.conditions;
for(const k of["source","audit"]){const a=tree(c[k+"Old"]),b=tree(c[k+"New"]);if(a.op!=="implies"||b.op!=="implies"||b.r.op!=="and"||a.l.raw!==b.l.raw||a.r.raw!==b.r.l.raw||tree(input.extra).raw!==b.r.r.raw)throw Error("whole parent plus exact extra "+k);}
if(U.count(old.header,c.sourceOld)!==1||U.count(auditParent,c.auditOld)!==1)throw Error("unique complete Pal replacement");
const header=old.header.replace("theorem "+oldName,"theorem "+endpoint).replace(c.sourceOld,c.sourceNew);
const settings=sourceParent.slice(sourceParent.indexOf("set_option autoImplicit"),sourceParent.indexOf("\nnamespace "));
const imports=[oldModule,"P196.Direct196Nongrowth.ThreeFiveSixFourteenFifteenOlder","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"];
const source=imports.map(x=>"import "+x).join("\n")+"\n\n/-! SOURCE_ONLY_UNCOMPILED. Preserve original24, SAME witnesses, matched stop and the entire parent. On the existing D19three/D20seventeen branch, join F21five/six/fourteen/fifteen to the SAME four older nongrowing rows; K21one then gives M21eleven and lowerM22one. The reflected M22 carry remains free. No caller, guard or room premise is added. -/\n"+settings+"\nnamespace "+module+"\n\n"+input.helpers+"\n\n"+header+" := "+proof+"\n#print axioms "+endpoint+"\nend "+module+"\n";
const oldfq=oldModule+"."+oldName,newfq=module+"."+endpoint;
const audit=auditParent.replace("import "+oldModule+"\n","import "+module+"\n").split(oldfq).join(newfq).replace(c.auditOld,c.auditNew);
const sig=U.signature(source,endpoint);
if(sig.names.length!==24||sig.binderText!==old.binderText)throw Error("original24 domain changed");
const metadata={schema:"p196-actual-D3-upstream-four-source-v1",status:"SOURCE_ONLY_UNCOMPILED",module,endpoint,imports,source:pin(source),audit:pin(audit),original_arity:24,original_arguments:sig.names,original_domain:sig.binderText,new_extra:input.extra,new_supplier_arities:[23,13],new_supplier_arguments:36,new_carry_bound_arguments:15,whole_parent:input.parent.pins,original_domain_unchanged:true,SAME_witnesses:["j","k","m","w","J","K","N","Q","matchedStop"],paths:input.paths,supplier:input.supplier.pins,literal_helpers:5,canonical_donor:input.donor.pins,source_type_pin:pin(sig.source_type),no_new_caller_or_guard_or_room:true,next_M_reflected_carry:"FREE",native:0};
const inverse={schema:"p196-actual-D3-upstream-four-parent-inverse-v1",parent:input.parent.pins,current:{source:pin(source),audit:pin(audit)},palChange:c,proof,literalPrivateHelpers:input.helpers,literalCanonicalSetup:input.setup,canonicalDonor:input.donor.pins,source_header_inverse:header.replace("theorem "+endpoint,"theorem "+oldName).replace(c.sourceNew,c.sourceOld)===old.header,audit_inverse:audit.replace("import "+module+"\n","import "+oldModule+"\n").split(newfq).join(oldfq).replace(c.auditNew,c.auditOld)===auditParent};
if(!inverse.source_header_inverse||!inverse.audit_inverse)throw Error("complete inverse");
return{source,audit,metadata,inverse};
