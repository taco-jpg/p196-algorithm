function reviewFourteenTwoNines(source,audit,parentSource,H){
  const results=[];
  const add=(id,pass,detail)=>results.push({id,pass:!!pass,detail});
  const binding=(text,bytes,sha,git)=>{const h=H.fingerprint(text);return h.bytes===bytes&&h.sha256===sha&&h.git_blob_sha1===git;};
  add("source_exact_immutable_binding",binding(source,8366,"94859c7d6a7b5aff57f3f60e9947c44eea2d8d9d64edd0afe44f4db5451e4fdc","d769cc936714456d72adfb7b74ee9e27a4990a84"),"Whole UTF-8 source");
  add("audit_exact_immutable_binding",binding(audit,1535,"765be77c71ac8295c4f1eddc5a337813c515b504bbf92096a25246af2cb06708","11b6741c41a2553ca69aace62ab44c67b0c57359"),"Whole UTF-8 literal audit");
  const publicName="same_fourteen_two_nines_future_return";
  const literalName="literal_same_fourteen_two_nines_future_return";
  function declaration(text,name){
    const at=text.indexOf("theorem "+name);
    if(at<0) throw new Error("Missing declaration "+name);
    const end=text.indexOf(" := by\n",at);
    if(end<0) throw new Error("Missing full header boundary");
    return text.slice(at,end);
  }
  const sh=declaration(source,publicName), ah=declaration(audit,literalName);
  const body=sh.slice(("theorem "+publicName).length);
  add("whole_literal_header_exact",ah.slice(("theorem "+literalName).length)===body,"All parameters, hypotheses and six conjunction fields");
  function binderNames(header){
    const out=[];let i=0;
    while(i<header.length){
      if(header[i]!== "("){i++;continue;}
      let level=1,j=i+1;
      for(;j<header.length&&level;j++){if(header[j]==="(")level++;else if(header[j]===")")level--;}
      if(level)throw new Error("Unbalanced binder");
      const chunk=header.slice(i+1,j-1);const colon=chunk.indexOf(":");
      if(colon>0)out.push(...chunk.slice(0,colon).trim().split(/\s+/));
      i=j;if(header.slice(i).trimStart().startsWith(":"))break;
    }return out;
  }
  const names=binderNames(body);
  const expected=["q","L","j","hq","hB","hi","hg","hB0","hC0","hsmall","qFourteen","qNine","qReturn","qLow","bLow","cLow","cCurrent"];
  add("exact_seventeen_binders",JSON.stringify(names)===JSON.stringify(expected),{actual:names,expected});
  add("literal_application_all_seventeen",audit.includes("  exact "+publicName+" "+expected.join(" ")+"\n"),"No omitted argument or new literal premise");
  const sourceImports=source.split("\n").filter(x=>x.startsWith("import "));
  add("sole_project_import",JSON.stringify(sourceImports)===JSON.stringify(["import P196.Foundations.LychrelDigitSums"]),sourceImports);
  add("literal_import",audit.split("\n").filter(x=>x.startsWith("import ")).join("\n")==="import FourteenTwoNinesFutureReturn","No supplier import hidden in literal audit");
  const helpers=["row_bit","row_high","row_low","row_ng","row_grow"];
  for(const name of helpers){
    const extract=t=>{
      const s=t.indexOf("private theorem "+name+" ");
      if(s<0)throw new Error("Missing helper "+name);
      const rest=t.slice(s),m=/\n(?:private theorem |theorem |def |#check|#print|end )/.exec(rest);
      return (m?rest.slice(0,m.index):rest).trim();
    };
    add("exact_retained_helper_"+name,extract(source)===extract(parentSource),"Exact existing helper body, no new mathematical credit");
  }
  const declarations=source.split("\n").filter(x=>/^(?:private )?theorem /.test(x));
  add("declaration_inventory",declarations.length===6&&declarations.filter(x=>x.startsWith("private ")).length===5,declarations);
  add("source_only_label",source.includes("SOURCE_ONLY_UNCOMPILED"),"No accepted object or native result inferred");
  add("no_unproved_placeholder",!/\b(?:sorry|admit|axiom)\b/.test(source.replace(/\/-[\s\S]*?-\//g,"").replace(/^#print axioms.*$/gm,"")),"Literal proof source has no placeholder or new axiom");
  add("no_unavailable_contradiction_spelling",!/\bby_contra\b/.test(source),"No use of prior unavailable tactic spelling");
  for(const [id,needle] of [
    ["same_B_definition","  let B := nextColumns q L\n"],
    ["same_C_definition","  let C := nextColumns B (L+1)\n"],
    ["admissibility_derived","      NormalizationBridge.admissible_next B (L+1) hB"],
    ["retained_d_bit","have dBit := row_bit q L (L-(j+1)) hq"],
    ["two_d_cases","rcases dCases with dZero | dOne"],
    ["first_reflected_B_zero","have bCutZero : carry B ((L+1)-(j+1))=0"],
    ["carry_equality","have backSame : carry q (L-(j+2))=carry q (L-(j+1))"],
    ["return_B_free_bit","have bAtReturn : B (j+2)=(9+carry q (L-(j+1)))%10"],
    ["zero_case_final_small","have outputSmall := hsmall (j+2) (by omega)"],
    ["zero_case_B_back_one","have backOne : carry B ((L+1)-(j+3))=1"],
    ["one_case_C_small","have sumSmall : C (j+2)+carry C (j+2)<10"],
    ["complete_conjunction","exact ⟨qReturn,qLowReturn,bLowFollowing,cLowFollowing,backSame,bAtReturn⟩"]
  ]) add(id,source.includes(needle),needle);
  const sq=source.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
  const aq=audit.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
  add("ordered_source_queries",JSON.stringify(sq)===JSON.stringify(["#check "+publicName,"#print axioms "+publicName]),sq);
  add("ordered_literal_queries",JSON.stringify(aq)===JSON.stringify(["#check "+publicName,"#print axioms "+publicName,"#check "+literalName,"#print axioms "+literalName]),aq);
  add("namespace_closure",source.endsWith("end P196.Research.FourteenTwoNinesFutureReturn\n"),"Exact source namespace end");
  return {schema:"p196-fourteen-two-nines-independent-source-data-v1",checks:results.length,passed:results.filter(x=>x.pass).length,failed:results.filter(x=>!x.pass).length,results,full_header:sh,literal_header:ah,source_queries:sq,audit_queries:aq};
}
