
return function build(input){
 const H=new Function(input.hash_helper+";return{utf8,sha256,gitBlob};")();
 const P=new Function(input.parser+";return{decl};")();
 const pin=s=>({bytes:H.utf8(s).length,sha256:H.sha256(H.utf8(s)),git_blob:H.gitBlob(H.utf8(s))});
 const hand=JSON.parse(input.handoff_text);
 const code=w=>w.reduce((a,d)=>a*19+d,1),word=w=>"["+w.join(",")+"]";
 function certificate(kind,c,width,bound){
  const rows=c.nodes.slice().sort((a,b)=>code(a.word)-code(b.word));
  function tree(lo,hi){if(lo>=hi)return null;const mid=Math.floor((lo+hi)/2);return{index:mid,row:rows[mid],left:tree(lo,mid),right:tree(mid+1,hi)};}
  const t=tree(0,rows.length);
  function term(q,indent=""){return q?"(RankTree.node "+code(q.row.word)+" "+word(q.row.word)+" "+q.row.rank+"\n"+indent+"  "+term(q.left,indent+"  ")+"\n"+indent+"  "+term(q.right,indent+"  ")+")":"RankTree.empty";}
  const name=i=>kind+"_row_"+String(i).padStart(3,"0");
  function proof(q){return q?"⟨"+proof(q.left)+", "+name(q.index)+", "+proof(q.right)+"⟩":"True.intro";}
  let s="private def "+kind+"RankTree : RankTree :=\n  "+term(t)+"\n\n";
  const roots=c.roots.map(x=>x.word),rootLiteral="["+roots.map(word).join(",")+"]";
  s+="def "+kind+"CutRoots : List Word := "+rootLiteral+"\n\n";
  rows.forEach((r,i)=>{s+="private theorem "+name(i)+" :\n    checkRow "+kind+"RankTree SevenColumn.prefixPredecessors "+word(r.word)+" "+r.rank+" = true := by\n  decide\n\n";});
  s+="private theorem "+kind+"_checked_rows :\n    CheckedRows "+kind+"RankTree SevenColumn.prefixPredecessors := by\n  unfold CheckedRows "+kind+"RankTree\n  exact "+proof(t)+"\n\n";
  const predicate=width===6?"sixWidthConflict":"EarlierFiveAncestryCuts.shortWidthConflict";
  s+="private theorem "+kind+"_checked_widths :\n    "+kind+"RankTree.All (fun w _r =>\n      w.length = "+width+" ∧ "+predicate+" w = true) := by\n  decide\n\n";
  s+="private theorem "+kind+"_checked_initials :\n    "+kind+"CutRoots.all (checkInitial "+kind+"RankTree "+bound+") = true := by\n  decide\n\n";
  return{source:s,rows,tree:t,roots,rootLiteral};
 }
 const six=certificate("six",hand.output.six_rank_certificate,6,5);
 const five=certificate("five",hand.output.five_rank_certificate,5,10);
 const source=input.preamble+input.helpers.map(x=>x.text.trimEnd()+"\n\n").join("")+six.source+five.source+input.type+input.proof;
 const d=P.decl(source,"theorem "+input.endpoint);
 const expanded=input.type.replace("theorem "+input.endpoint,"example").replace(/\bsixCutRoots\b/g,six.rootLiteral).replace(/\bfiveCutRoots\b/g,five.rootLiteral);
 const audit="import "+input.module+"\n\nopen DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory\nopen DecimalPrefixObstruction SevenColumnProjection SevenColumn.Certificate\n\n"+expanded+" :=\n  "+input.module+"."+input.endpoint+" n t hn ht d L hd hL\n\n#print axioms "+input.module+"."+input.endpoint+"\n";
 const metadata={schema:"p196-full-public-endpoints-v1",status:"SOURCE_ONLY_UNCOMPILED",module:input.module,source_path:input.module.split(".").at(-1)+".lean.txt",audit_path:"ImportedAudit.lean.txt",source:pin(source),audit:pin(audit),full_endpoint_count:1,public_argument_counts:[8],literal_imports:["P196.Direct196Nongrowth.EarlierFiveAncestryCuts"],endpoints:[{name:input.endpoint,fully_qualified_name:input.module+"."+input.endpoint,argument_count:8,argument_names:d.names,complete_public_header:d.header,source_type:d.domain+" :\n    "+d.result,definition_expanded_imported_example:audit.slice(audit.indexOf("example"),audit.indexOf("\n#print")).trimEnd()+"\n"}],source_authorities:{fixed_data:pin(input.handoff_text),six_literal_supplier:pin(input.six_supplier.source),six_independent_review:pin(input.six_supplier.review),six_status:input.six_supplier.source_status,accepted_contexts:input.contexts.map(x=>({path:x.path,pin:x.pin,status:x.status}))},scope:input.scope};
 return{source,audit,metadata,metadataText:JSON.stringify(metadata,null,2)+"\n",six,five};
};
