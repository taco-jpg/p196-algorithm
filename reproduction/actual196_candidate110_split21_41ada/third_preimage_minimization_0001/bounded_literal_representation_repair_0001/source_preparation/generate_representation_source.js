function generateThirdRepresentation(source,genericDraft,H){
 const arrays=[
  {name:"originalTransitions",alpha:"Array Nat",count:7877,chunk:64,rows:true},
  {name:"originalTerminalMasks",alpha:"Nat",count:7877,chunk:256,rows:false},
  {name:"stateMap",alpha:"Nat",count:7877,chunk:256,rows:false},
  {name:"quotientTransitions",alpha:"Array Nat",count:5817,chunk:64,rows:true},
  {name:"quotientTerminalMasks",alpha:"Nat",count:5817,chunk:256,rows:false}
 ];
 function parseEntries(inner){
  const out=[];let level=0,start=0;
  for(let i=0;i<inner.length;i++){const c=inner[i];if(c==="[")level++;else if(c==="]")level--;else if(c===","&&level===0){out.push(inner.slice(start,i).trim());start=i+1;}if(level<0)throw Error("unbalanced literal");}
  const tail=inner.slice(start).trim();if(tail)out.push(tail);
  if(level!==0||out.some(x=>x===""))throw Error("invalid literal entry boundary");return out;
 }
 const replacements=[],collections=[];
 for(const a of arrays){
  const declStart=source.indexOf("def "+a.name+" :");if(declStart<0)throw Error("missing "+a.name);
  const arrayStart=source.indexOf("#[",declStart);let level=1,end=arrayStart+2;
  while(end<source.length&&level){if(source[end]==="[")level++;else if(source[end]==="]")level--;end++;}
  if(level)throw Error("unclosed "+a.name);
  const oldDeclaration=source.slice(declStart,end),inner=source.slice(arrayStart+2,end-1),entries=parseEntries(inner);
  if(entries.length!==a.count)throw Error("entry count "+a.name);
  const atom=/^\d+$/;
  for(const e of entries){if(a.rows){if(!e.startsWith("#[")||!e.endsWith("]"))throw Error("row syntax");const ts=parseEntries(e.slice(2,-1));if(ts.length!==19||ts.some(t=>!atom.test(t)))throw Error("row width or token");}else if(!atom.test(e))throw Error("scalar token");}
  let out="/- Bounded literal representation; exact saved entries, in original order. -/\n";
  const leafNodes=[],leafRecords=[];
  for(let start=0,index=0;start<entries.length;start+=a.chunk,index++){
   const endIndex=Math.min(start+a.chunk,entries.length),xs=entries.slice(start,endIndex),name=a.name+"_leaf_"+String(index).padStart(4,"0");
   const literal=a.rows?"#[\n"+xs.map(e=>"    "+e).join(",\n")+"\n  ]":"#["+xs.join(", ")+"]";
   out+="private def "+name+" : ChunkedLiteral ("+a.alpha+") "+xs.length+" :=\n  literalLeaf "+literal+" (by rfl)\n\n";
   leafNodes.push({name,count:xs.length,depth:0});leafRecords.push({name,start,end:endIndex,count:xs.length,entry_text_sha256:H.pinText(xs.join("\n")).sha256});
  }
  let nodeCounter=0;const internal=[];
  function build(nodes){
   if(nodes.length===1)return nodes[0];
   const cut=Math.floor(nodes.length/2),left=build(nodes.slice(0,cut)),right=build(nodes.slice(cut));
   const name=a.name+"_node_"+String(nodeCounter++).padStart(4,"0"),count=left.count+right.count,depth=Math.max(left.depth,right.depth)+1;
   out+="private def "+name+" : ChunkedLiteral ("+a.alpha+") "+count+" :=\n  literalJoin "+left.name+" "+right.name+"\n\n";
   internal.push({name,left:left.name,right:right.name,left_count:left.count,right_count:right.count,count,depth});
   return {name,count,depth};
  }
  const root=build(leafNodes);
  out+="private abbrev "+a.name+"_tree : ChunkedLiteral ("+a.alpha+") "+a.count+" :=\n  "+root.name+"\n\n";
  out+=source.slice(declStart,arrayStart)+a.name+"_tree.values\n#check "+a.name;
  replacements.push({start:declStart,end,old:oldDeclaration,text:out});
  collections.push({...a,old_declaration:H.pinText(oldDeclaration),new_declaration:H.pinText(out),entry_text_sha256:H.pinText(entries.join("\n")).sha256,leaf_count:leafNodes.length,internal_count:internal.length,max_depth:root.depth,leaves:leafRecords,internal,old_declaration_raw:oldDeclaration,entries});
 }
 let result=source;
 for(const e of replacements.slice().sort((a,b)=>b.start-a.start))result=result.slice(0,e.start)+e.text+result.slice(e.end);
 const genericStart=genericDraft.indexOf("private structure ChunkedLiteral"),genericEnd=genericDraft.indexOf("\nend Agent104.",genericStart);
 if(genericStart<0||genericEnd<0)throw Error("generic proof boundary");
 const generic=genericDraft.slice(genericStart,genericEnd).trim()+"\n\n";
 const anchor="def quotientStates : Nat := 5817\n";
 if(result.split(anchor).length!==2)throw Error("generic insertion anchor");
 result=result.replace(anchor,anchor+"\n"+generic);
 const fast=String.raw`private def fastMapState (s : Nat) : Nat := stateMap_tree.read s 0
private def fastOriginalStep (s : Nat) (a : Fin 19) : Nat :=
  (originalTransitions_tree.read s #[]).getD a.val 0
private def fastQuotientStep (s : Nat) (a : Fin 19) : Nat :=
  (quotientTransitions_tree.read s #[]).getD a.val 0
private def fastOriginalOutput (s : Nat) : Nat :=
  originalTerminalMasks_tree.read s 0
private def fastQuotientOutput (s : Nat) : Nat :=
  quotientTerminalMasks_tree.read s 0

private theorem fastMapState_eq (s : Nat) :
    fastMapState s = mapState s := by
  simpa only [fastMapState, mapState, stateMap] using
    (stateMap_tree.read_eq s 0)

private theorem fastOriginalStep_eq (s : Nat) (a : Fin 19) :
    fastOriginalStep s a = originalStep s a := by
  simpa only [fastOriginalStep, originalStep, originalTransitions] using
    congrArg (fun row : Array Nat => row.getD a.val 0)
      (originalTransitions_tree.read_eq s #[])

private theorem fastQuotientStep_eq (s : Nat) (a : Fin 19) :
    fastQuotientStep s a = quotientStep s a := by
  simpa only [fastQuotientStep, quotientStep, quotientTransitions] using
    congrArg (fun row : Array Nat => row.getD a.val 0)
      (quotientTransitions_tree.read_eq s #[])

private theorem fastOriginalOutput_eq (s : Nat) :
    fastOriginalOutput s = originalOutput s := by
  simpa only [fastOriginalOutput, originalOutput, originalTerminalMasks] using
    (originalTerminalMasks_tree.read_eq s 0)

private theorem fastQuotientOutput_eq (s : Nat) :
    fastQuotientOutput s = quotientOutput s := by
  simpa only [fastQuotientOutput, quotientOutput, quotientTerminalMasks] using
    (quotientTerminalMasks_tree.read_eq s 0)

/-! Both earlier 600-second attempts ended with empty compiler logs. Their
failure records do not localize the timeout. This representation keeps the
same literal entries and public API, but gives data elaboration bounded named
leaves and finite certificates a balanced lookup path. No speedup is assumed.
The #check commands are progress diagnostics, not proof acceptance. -/
`;
 const commentStart=result.indexOf("/-! The prior monolithic certificate"),commentEnd=result.indexOf("#check quotientRun",commentStart);
 if(commentStart<0||commentEnd<0)throw Error("old representation comment");
 result=result.slice(0,commentStart)+fast+result.slice(commentEnd);
 const rowStart=result.indexOf("private abbrev transitionMaskRow"),rowEnd=result.indexOf("\n\nprivate theorem transition_mask_block_0000",rowStart);
 if(rowStart<0||rowEnd<0)throw Error("row boundary");
 const oldRow=result.slice(rowStart,rowEnd),names={mapState:"fastMapState",originalStep:"fastOriginalStep",quotientStep:"fastQuotientStep",originalOutput:"fastOriginalOutput",quotientOutput:"fastQuotientOutput"};
 let newRow=oldRow;for(const[a,b]of Object.entries(names))newRow=newRow.replace(new RegExp("\\b"+a+"\\b","g"),b);
 result=result.slice(0,rowStart)+newRow+result.slice(rowEnd);
 const certStart=result.indexOf("theorem transition_mask_certificate"),certBody=result.indexOf(":= by",certStart),certEnd=result.indexOf("private theorem run_equivalence",certBody);
 if(certStart<0||certBody<0||certEnd<0)throw Error("certificate boundary");
 const publicHeader=result.slice(certStart,certBody),assembly=result.slice(certBody+5,certEnd);
 const fastCert="private theorem transition_mask_fast_certificate :\n    ∀ s : Fin originalStates, transitionMaskRow s.val := by"+assembly;
 const transfer=publicHeader+String.raw`:= by
  intro s
  simpa only [transitionMaskRow, fastMapState_eq, fastOriginalOutput_eq,
    fastQuotientOutput_eq, fastOriginalStep_eq, fastQuotientStep_eq] using
      (transition_mask_fast_certificate s)

`;
 result=result.slice(0,certStart)+fastCert+transfer+result.slice(certEnd);
 return {source:result,collections,generic,fast,row:{old:oldRow,current:newRow},public_certificate_header:publicHeader,assembly,semantic_evaluation:false,scope:"Exact source-text partition, named balanced representation and generic lookup-proof preparation only."};
}
