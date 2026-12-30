
const {H,U,tree}=new Function(input.utilities+"return{H,U,tree};")();
const pin=H.textPin,sourceParent=input.parent.source,auditParent=input.parent.audit,oldName=input.parent.endpoint,oldModule=input.parent.module;
if(pin(sourceParent).git_blob!=="34f787e8055bf844deb68ace30dd5c84cd6b7b22"||pin(auditParent).git_blob!=="e71c2f227b9db3dc53c72b4de3687eefcb96ea46")throw Error("parent pair");
if(pin(input.supplier.source).git_blob!=="6be10dfe794cbdef7fac7a06de5acb120c3a7a67")throw Error("supplier");
const module="P196.Direct196Nongrowth.ActualElevenOlderThirdSeventeenOneFiveTwoSevenFourThreeFollowing",endpoint="actual196_older_third_seventeen_one_five_two_seven_four_three_following";
const old=U.signature(sourceParent,oldName),c=input.conditions;
for(const k of["source","audit"]){const a=tree(c[k+"Old"]),b=tree(c[k+"New"]);if(a.op!=="implies"||b.op!=="implies"||b.r.op!=="and"||a.l.raw!==b.l.raw||a.r.raw!==b.r.l.raw||tree(input.extra).raw!==b.r.r.raw)throw Error("whole parent plus exact extra "+k);}
if(U.count(old.header,c.sourceOld)!==1||U.count(auditParent,c.auditOld)!==1)throw Error("unique complete Pal replacement");
const header=old.header.replace("theorem "+oldName,"theorem "+endpoint).replace(c.sourceOld,c.sourceNew);
const settings=sourceParent.slice(sourceParent.indexOf("set_option autoImplicit"),sourceParent.indexOf("\nnamespace "));
const source="import "+oldModule+"\nimport P196.Direct196Nongrowth.ThreeTwelveSevenFollowing\n\n/-! SOURCE_ONLY_UNCOMPILED. Preserve original24, SAME witnesses, matched stop and the entire guarded D3 parent. The existing D19three/D20seventeen consequent now yields F20three/A20twelve/E20seven and six correlated following rows. No extra caller, guard or room premise. -/\n"+settings+"\nnamespace "+module+"\n\n"+header+" := "+input.proof+"\n#print axioms "+endpoint+"\nend "+module+"\n";
const oldfq=oldModule+"."+oldName,newfq=module+"."+endpoint;
const audit=auditParent.replace("import "+oldModule+"\n","import "+module+"\n").split(oldfq).join(newfq).replace(c.auditOld,c.auditNew);
const sig=U.signature(source,endpoint);
if(sig.names.length!==24||sig.binderText!==old.binderText)throw Error("original24 domain changed");
const metadata={schema:"p196-actual-D3-three-following-source-v1",status:"SOURCE_ONLY_UNCOMPILED",module,endpoint,source:pin(source),audit:pin(audit),original_arity:24,original_arguments:sig.names,original_domain:sig.binderText,new_extra:input.extra,new_supplier_arity:22,whole_parent:input.parent.pins,original_domain_unchanged:true,SAME_witnesses:["j","k","m","w","J","K","N","Q","matchedStop"],paths:input.paths,supplier:input.supplier.pins,source_type_pin:pin(sig.source_type),no_new_caller_or_guard_or_room:true,native:0};
const inverse={schema:"p196-actual-D3-three-following-parent-inverse-v1",parent:input.parent.pins,current:{source:pin(source),audit:pin(audit)},palChange:c,proof:input.proof,source_header_inverse:header.replace("theorem "+endpoint,"theorem "+oldName).replace(c.sourceNew,c.sourceOld)===old.header,audit_inverse:audit.replace("import "+module+"\n","import "+oldModule+"\n").split(newfq).join(oldfq).replace(c.auditNew,c.auditOld)===auditParent};
if(!inverse.source_header_inverse||!inverse.audit_inverse)throw Error("complete inverse");
return{source,audit,metadata,inverse};
