
function runChecks(input,H){
 const A=Function(input.helper_source+";return {apiDecl,publicExample,binderArgs,topAssign,topColon,balanced,combine,decl};")();
 const blocks=Function(input.assertion_extractor_source+";return assertionBlocks;")();
 const checks=[];
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 function check(name,ok,detail){checks.push({name,pass:!!ok,...(detail===undefined?{}:{detail})});}
 function ident(name,item){check(name+" full identity",same(H.ident(item.body),item.identity));}
 ident("selected source",input.source);
 for(const o of input.owners)ident("owner "+o.key,o);
 for(const a of input.audits)ident("audit "+a.key,a);
 const src=input.source.body;
 const ownerByHash=Object.fromEntries(input.owners.map(o=>[o.identity.git_blob,o]));
 const sd=input.api.source_declarations;
 const pd=input.api.public_declarations;
 const im=input.api.imported_declarations;
 check("source has one public and twelve private declarations",sd.length===13&&pd.length===1&&(src.match(/^private (?:def|theorem) /gm)||[]).length===12&&(src.match(/^theorem /gm)||[]).length===1);
 check("single literal direct project import",same([...src.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Actual196TwoFourteenOuterDescent"]));
 check("only autoImplicit and async options",same([...src.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),["autoImplicit false","Elab.async false"]));
 check("source has no sorry/admit/axiom/unsafe/native_decide",!/^\s*(?:axiom|opaque)\b|\b(?:sorry|admit|native_decide|unsafe)\b/m.test(src));
 check("source delimiters balanced",A.balanced(src));
 check("single exact public query",same([...src.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),["seven_step_six_columns_refinement"]));
 for(const d of sd){
  check("source span "+d.name,src.slice(d.offset,d.offset+d.declaration.length)===d.declaration);
  check("source header "+d.name,d.declaration.slice(0,A.topAssign(d.declaration)).trim()===d.header);
  check("source body "+d.name,d.declaration.slice(A.topAssign(d.declaration)+2).trim()===d.body);
  check("source binders "+d.name,same(A.binderArgs(d.binders),d.args)&&d.arity===d.args.length);
  check("source owner "+d.name,same(d.owner,input.source.identity));
 }
 const publicAudit=input.audits[0].body, importedAudit=input.audits[1].body, combined=input.audits[2].body;
 const commonPrefix=publicAudit.slice(0,publicAudit.indexOf("example"));
 function rendered(decls){return commonPrefix+decls.map(d=>(d.assertion||A.publicExample(d))+"\n\n#print axioms "+d.qualified+"\n").join("\n");}
 check("complete public audit reconstruction",rendered(pd)===publicAudit);
 check("complete imported audit reconstruction",rendered(im)===importedAudit);
 check("complete combined audit reconstruction",rendered(pd.concat(im))===combined);
 for(const [label,b,ds,args] of [["public",publicAudit,pd,28],["imported",importedAudit,im,89],["combined",combined,pd.concat(im),117]]){
  const bs=blocks(b);
  check(label+" exact declaration count",bs.length===ds.length);
  check(label+" exact argument total",bs.reduce((n,x)=>n+A.binderArgs(x.slice("example".length,A.topColon(x))).length,0)===args);
  check(label+" exact ordered axiom query list",same([...b.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),ds.map(d=>d.qualified)));
  check(label+" balanced delimiters",A.balanced(b));
  ds.forEach((d,i)=>check(label+" full assertion "+d.qualified,bs[i]===(d.assertion||A.publicExample(d))));
 }
 for(const d of im){
  const o=ownerByHash[d.owner.git_blob];
  check("import owner found "+d.qualified,!!o);
  check("import full literal span "+d.qualified,!!o&&o.body.slice(d.offset,d.offset+d.declaration.length)===d.declaration);
  check("import full header "+d.qualified,d.recursive_equations?d.declaration.startsWith(d.header+"\n"):d.declaration.slice(0,A.topAssign(d.declaration)).trim()===d.header);
  check("import body "+d.qualified,d.recursive_equations?d.assertion.includes("funext n\n  cases n <;> rfl"):d.declaration.slice(A.topAssign(d.declaration)+2).trim()===d.body);
  check("import ordered binders "+d.qualified,same(A.binderArgs(d.binders),d.args)&&d.args.length===d.arity);
 }
 check("fourteen complete imported body checks",im.filter(d=>d.kind==="def"||d.kind==="abbrev").length===14);
 check("no copied proof in public audit",!publicAudit.includes("rcases history")&&publicAudit.includes("exact "+pd[0].qualified+" "+pd[0].args.join(" ")));
 const frame="SevenStepFrame t L d e1 e2 e3 e4 e5 e6 e7\n      J1 J2 J3 J4 J5 J6 J7 p z r n0 n4 a b c n7";
 check("same entire frame premise",pd[0].binders.includes("(history : "+frame+")"));
 check("same entire frame first conclusion",pd[0].type.startsWith(frame+" ∧"));
 check("same six-prefix second conclusion",pd[0].type.includes("wordPrefix (columnSum d L) 6 = [2,14,11,17,9,11] ∧\n    14 ≤ L"));
 check("all exact public arguments",same(pd[0].args,["t","L","d","e1","e2","e3","e4","e5","e6","e7","J1","J2","J3","J4","J5","J6","J7","p","z","r","n0","n4","a","b","c","n7","history","rowPrefix"]));
 check("entire original frame retained first",src.includes("have retained := history")&&src.includes("exact ⟨retained,rowPrefix,strongerRoom,firstSix,secondSix,thirdSix,nOne,"));
 check("no new predecessor or canonical witness chosen",!src.includes("previous_columns")&&!src.includes("canonical_unique")&&!/obtain\s+⟨(?:e|d|J)[0-9]/.test(src));
 check("all three canonical supplies internal",["step1.1","step2.1","step3.1"].every(x=>src.includes("NormalizationBridge.canonical_admissible _ _ _ "+x)));
 check("original room is extracted before ports",src.indexOf("baseRoom,firstRow")<src.indexOf("have xc4"));
 check("all derived ports precede new width12",src.indexOf("have room : 12 ≤ L")>src.indexOf("have thirdSix"));
 check("new width14 follows width12",src.indexOf("have strongerRoom : 14 ≤ L")>src.indexOf("have room : 12 ≤ L"));
 check("n0 derives from literal actual cut",src.includes("change n0 = carry Y (J2 - 4) at nCut")&&src.includes("have nOne : n0 = 1 := nCut.trans yBack4"));
 check("true odd center exclusion",src.includes("have even := ay.2.2.2.2 5 (by omega) (by omega)")&&src.includes("rw [y5] at even"));
 check("true even-width same-cut exclusion",src.includes("have sameCut : J2 - 6 = 6 := by omega")&&src.includes("have backwardZero := yBack6\n      rw [sameCut] at backwardZero"));
 const portStrings=[
 "carry (columnSum e1 J1) 5 = 1","carry (columnSum e1 J1) (J1 - 5) = 0","carry (columnSum e1 J1) 6 = 0","carry (columnSum e1 J1) (J1 - 6) = 0",
 "carry (columnSum e2 J2) 5 = 1","carry (columnSum e2 J2) (J2 - 4) = 1","carry (columnSum e2 J2) 6 = 1","carry (columnSum e2 J2) (J2 - 5) = 0","carry (columnSum e2 J2) (J2 - 6) = 0",
 "carry (columnSum e3 J3) 5 = 0","carry (columnSum e3 J3) (J3 - 5) = 0","carry (columnSum e3 J3) 6 = 0","carry (columnSum e3 J3) (J3 - 6) = 1"];
 portStrings.forEach((p,i)=>check("exact appended actual port "+(i+1),pd[0].type.includes(p)));
 const inv=input.inverse;
 check("add-only forward reconstructs exact source",inv.operation.before===null&&inv.operation.after===src&&same(inv.operation.identity,input.source.identity));
 check("add-only inverse removes only exact added source",inv.inverse.kind==="remove_exact_added_file"&&inv.inverse.path===inv.operation.path&&same(inv.inverse.required_identity,input.source.identity)&&inv.inverse.restores===null);
 for(const j of inv.copied_private_adapters){
  const o=ownerByHash[j.donor.git_blob];
  check("literal donor helper "+j.name,o&&o.body.slice(j.donor_offset,j.donor_offset+j.declaration.length)===j.declaration&&src.slice(j.recipient_offset,j.recipient_offset+j.declaration.length)===j.declaration);
 }
 const draftMap=Object.fromEntries(input.history.preserved_computed_drafts.map(x=>[x.identity.git_blob,x.body]));draftMap[input.source.identity.git_blob]=src;
 for(const tr of input.history.transitions){
  const before=draftMap[tr.from.git_blob],after=draftMap[tr.to.git_blob],e=tr.edit;
  check("history forward "+tr.from.git_blob,before.slice(e.offset,e.offset+e.before.length)===e.before&&before.slice(0,e.offset)+e.after+before.slice(e.offset+e.before.length)===after);
  check("history inverse "+tr.to.git_blob,after.slice(e.offset,e.offset+e.after.length)===e.after&&after.slice(0,e.offset)+e.before+after.slice(e.offset+e.after.length)===before);
 }
 check("historical drafts remain computed-only",input.history.preserved_computed_drafts.every(x=>x.status==="COMPUTED_ONLY"));
 check("module-label correction changes no source/native claim",input.history.module_label_correction.source_status_change===false&&input.history.module_label_correction.native_result_change===false);
 check("explicit no-native scope",Object.values(input.api.native).every(x=>x===0));
 return {status:checks.every(x=>x.pass)?"PASS_DATA_ONLY":"FAIL_DATA_ONLY",total:checks.length,passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,scope:"Exact text/type/body/identity/reconstruction checks only; no Lean parser or proof execution."};
}
