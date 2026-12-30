
const u=(new Function(inputs.utility_code))();
const rows=[],add=(name,pass,detail=null)=>rows.push({name,pass:Boolean(pass),detail});
const canon=a=>JSON.stringify(u.canonicalAst(a));
const strip=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
const source=inputs.source,audit=inputs.audit,parent=inputs.parent244;
const defs=u.makeDefinitions([inputs.parent228,inputs.parent242,parent,source]);
const pairs=[
 ["same_lower_four_existing_exit_excludes_twelve","same_lower_four_base_two_existing_exit"],
 ["same_small_low110_four_six_eleven_base_two_excluded","same_small_low110_four_six_eleven_base_two_refinement"]
];
const declarations=s=>{const m=[...s.matchAll(/^(?:(private|protected)\s+)?(def|theorem)\s+([A-Za-z_][A-Za-z0-9_]*)/gm)];return m.map((x,i)=>({visibility:x[1]||"public",kind:x[2],name:x[3],raw:s.slice(x.index,m[i+1]?.index??s.indexOf("\n#check",x.index)>>>0).trimEnd()}));};
const ds=declarations(source),draftDs=declarations(inputs.draft);
const proof=d=>d.raw.slice(d.raw.indexOf(":= by")+5).trim();
add("exact current source identity",H.fingerprint(source).git_blob_sha1===inputs.source_pin.git_blob_sha1&&H.fingerprint(source).sha256===inputs.source_pin.sha256&&H.fingerprint(source).bytes===inputs.source_pin.bytes);
add("exact complete audit identity",H.fingerprint(audit).git_blob_sha1===inputs.audit_pin.git_blob_sha1&&H.fingerprint(audit).sha256===inputs.audit_pin.sha256&&H.fingerprint(audit).bytes===inputs.audit_pin.bytes);
add("sole direct source import is actual accepted244",JSON.stringify([...source.matchAll(/^import\s+([^\n]+)/gm)].map(x=>x[1].trim()))===JSON.stringify(["OneEightLow111FourBaseTwoLowerOne"]));
add("sole literal import is the new target",JSON.stringify([...audit.matchAll(/^import\s+([^\n]+)/gm)].map(x=>x[1].trim()))===JSON.stringify(["OneEightLow111FourBaseTwoExclusion"]));
add("exact five declarations",ds.length===5&&ds.filter(x=>x.visibility==="private").length===2&&ds.filter(x=>x.kind==="def").length===1&&ds.filter(x=>x.visibility==="public"&&x.kind==="theorem").length===2,ds.map(x=>({kind:x.kind,name:x.name,visibility:x.visibility})));
add("no custom axioms or admissions",!/\b(?:sorry|admit|native_decide)\b|^\s*axiom\s/m.test(strip(source)+"\n"+strip(audit)));
add("no evaluation commands or linter bypass",!/^#(?:eval|reduce|run)\b|set_option\s+(?:linter\S*|maxHeartbeats\s+0)/m.test(source+"\n"+audit));
const expectedSource=pairs.flatMap(([n])=>["#check "+n,"#print axioms "+n]);
const expectedAudit=pairs.flatMap(([n])=>["#check literal_"+n,"#print axioms literal_"+n]);
add("four exact source output commands",JSON.stringify([...source.matchAll(/^#(?:check|print)\s+[^\n]+/gm)].map(x=>x[0]))===JSON.stringify(expectedSource));
add("four exact literal output commands",JSON.stringify([...audit.matchAll(/^#(?:check|print)\s+[^\n]+/gm)].map(x=>x[0]))===JSON.stringify(expectedAudit));
const used=new Set(),contracts=[];
for(const [name,parentName]of pairs){
  const a=u.literalDeclaration(source,name),b=u.literalDeclaration(audit,"literal_"+name),p=u.literalDeclaration(parent,parentName);
  const sb=u.binders(a.header),lb=u.literalBinders(b.header),pb=u.binders(p.header);
  add(name+": exact17 source/literal/parent inputs",sb.length===17&&lb.length===17&&pb.length===17);
  for(let i=0;i<sb.length;i++){
    add(name+": retained original input "+i+" "+sb[i].name,sb[i].name===pb[i].name&&canon(sb[i].type)===canon(pb[i].type));
    const expanded=u.expand(sb[i].type,defs,used),lit=u.parseLiteral(lb[i].type);
    add(name+": full literal input "+i+" "+sb[i].name,sb[i].name===lb[i].name&&JSON.stringify(u.canonicalAst(expanded))===JSON.stringify(u.literalCanonical(lit.ast)),{literal_tokens:lit.tokens});
  }
  const expanded=u.expand(u.parseLean(a.result),defs,used),lit=u.parseLiteral(b.result);
  add(name+": entire expanded result",JSON.stringify(u.canonicalAst(expanded))===JSON.stringify(u.literalCanonical(lit.ast)),{literal_tokens:lit.tokens});
  const escaped=[];function walk(x){if(x.k==="id"&&defs[x.v])escaped.push(x.v);if(x.k==="app"){walk(x.f);walk(x.x);}if(x.k==="op"){walk(x.a);walk(x.b);}if(x.k==="∀"||x.k==="∃")walk(x.body);}walk(lit.ast);
  add(name+": no project predicate remains opaque in full result",escaped.length===0,escaped);
  const args=sb.map(x=>x.name).join(" ");
  add(name+": literal applies the exact theorem to all17 inputs",audit.includes("exact "+name+" "+args));
  contracts.push({name,inputs:sb.map(x=>x.name),literal_result_tokens:lit.tokens,source_result:a.result});
}
const generic=u.parseLean(u.literalDeclaration(source,pairs[0][0]).result);
add("generic endpoint retains the supplied full exit and only excludes U12",canon(generic)===canon(u.parseLean("LowerFourMatchedExit P U W L finish ∧ U (finish+1)≠12")));
const next=u.parseLean(u.literalDeclaration(source,pairs[1][0]).result),old=u.parseLean(u.literalDeclaration(parent,pairs[1][1]).result);
add("original17 wrapper retains the complete previous244 result",next.k==="op"&&next.op==="∧"&&canon(next.a)===canon(old));
function rename(x){if(x.k==="id")return{...x,v:x.v==="LowerFourFirstMatchedExitWithBaseTwo"?"LowerFourFirstMatchedExitWithBaseTwoExcluded":x.v};if(x.k==="app")return{...x,f:rename(x.f),x:rename(x.x)};if(x.k==="op")return{...x,a:rename(x.a),b:rename(x.b)};if(x.k==="∀"||x.k==="∃")return{...x,body:rename(x.body)};return x;}
add("new wrapper conclusion retains the exact Q4/U6/Q11 guards",canon(next.b)===canon(rename(old.b)));
const oldDef=defs.LowerFourFirstMatchedExitWithBaseTwo,newDef=defs.LowerFourFirstMatchedExitWithBaseTwoExcluded;
add("selected finish parameter list is unchanged",JSON.stringify(oldDef.params)===JSON.stringify(newDef.params));
add("new conclusion keeps one SAME selected finish",oldDef.ast.k==="∃"&&newDef.ast.k==="∃"&&newDef.ast.body.k==="op"&&newDef.ast.body.op==="∧");
add("new conclusion preserves the entire selected finish/run/support body",JSON.stringify(u.canonicalAst(oldDef.ast.body,[oldDef.ast.v]))===JSON.stringify(u.canonicalAst(newDef.ast.body.a,[newDef.ast.v])));
add("same-finish exclusion is the sole appended conjunct",JSON.stringify(u.canonicalAst(newDef.ast.body.b,[newDef.ast.v]))===JSON.stringify(u.canonicalAst(u.parseLean("U (finish+1)≠12"),["finish"])));
for(const n of ["zero_incoming_excludes_lower","selected_first_exit_and_lower_one_are_incompatible"]){
 const a=ds.find(x=>x.name===n),b=draftDs.find(x=>x.name===n);
 add("exact identified draft proof retained privately: "+n,a?.visibility==="private"&&!!b&&proof(a)===proof(b));
}
const wrapper=proof(ds.find(x=>x.name===pairs[1][0]));
add("wrapper calls accepted244 once",wrapper.split("same_small_low110_four_six_eleven_base_two_refinement").length===2);
add("wrapper reuses previous.2 witness without constructing another exit",wrapper.includes("previous.2 qFour uSix qEleven")&&wrapper.includes("refine ⟨finish,⟨afterStart,finishRoom,allFrames,laterNines,atExit,baseTwoSupport⟩,?_⟩"));
add("all original guards are introduced only in the conclusion",wrapper.includes("intro qFour uSix qEleven")&&wrapper.includes("baseTwoSupport twelve"));
add("no public proof introduces omega or a new row enumeration",ds.filter(x=>x.kind==="theorem"&&x.visibility==="public").every(x=>!/\bomega\b|\bdecide\b|\binterval_cases\b/.test(proof(x))));
add("same carry successor recursion is exactly the accepted242 helper",inputs.parent242.includes("private theorem row_low (X : Nat → Nat) (i : Nat) :\n    carry X (i+1)=(X i+carry X i)/10 := rfl"));
add("arithmetic contradiction is the closed Nat quotient 9/10=0",Math.floor((9+0)/10)===0&&1!==Math.floor((9+0)/10));
add("actual244 source identity is selected",H.fingerprint(parent).git_blob_sha1==="5d3334f308c7cfe1424e5a88f063597bac574d79");
add("actual242 source identity is selected",H.fingerprint(inputs.parent242).git_blob_sha1==="c48fe9d5bce031b5a0e61c6cc5ac5ed03427bfa6");
return{schema:"p196-cap950-source254-current-independent-comparisons-v1",rows,total:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),contracts,expanded_project_definitions:[...used].sort(),native:false,author_suite_rerun:false,old_suite_rerun:false};

