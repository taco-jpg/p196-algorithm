function splitCheckedRows(original) {
  const marker="def rankTree : RankTree :=";
  const begin=original.indexOf(marker)+marker.length;
  const end=original.indexOf("\n\nprivate theorem checked_rows",begin);
  if(begin<marker.length||end<0)throw Error("tree boundary");
  const expr=original.slice(begin,end),tokens=expr.match(/RankTree\.node|RankTree\.empty|[()[\],]|\d+/g)||[];
  if(expr.replace(/RankTree\.node|RankTree\.empty|[()[\],]|\d+|\s+/g,""))throw Error("tree syntax");
  let cursor=0; const expect=t=>{if(tokens[cursor++]!==t)throw Error("expected "+t);};
  const num=()=>{const t=tokens[cursor++];if(!/^\d+$/.test(t||""))throw Error("number");return Number(t);};
  function parse() {
    if(tokens[cursor]==="("){cursor++;const x=parse();expect(")");return x;}
    if(tokens[cursor]==="RankTree.empty"){cursor++;return null;}
    expect("RankTree.node");const key=num();expect("[");const word=[];
    while(tokens[cursor]!=="]"){word.push(num());if(tokens[cursor]===",")cursor++;else if(tokens[cursor]!=="]")throw Error("word");}
    expect("]");const rank=num(),left=parse(),right=parse();return{key,word,rank,left,right};
  }
  const tree=parse();if(cursor!==tokens.length)throw Error("trailing tokens");
  const rows=[];function visit(n){if(!n)return;visit(n.left);n.id=rows.length;rows.push(n);visit(n.right);}visit(tree);
  if(rows.length!==171||rows.some((n,i)=>n.key!==n.word.reduce((k,x)=>19*k+x,1)||(i&&rows[i-1].key>=n.key)))throw Error("rows");
  const name=n=>"checked_row_"+String(n.id).padStart(3,"0");
  const lines=["/- Separate proofs for the same171 original row checks. -/"];
  for(const n of rows){lines.push("private theorem "+name(n)+" :","    checkRow rankTree sixCyclePredecessors ["+n.word.join(",")+"] "+n.rank+" = true := by","  decide","");if(n.id%16===15||n.id===170)lines.push("#check "+name(n),"");}
  function assemble(n){return n?"⟨"+assemble(n.left)+", "+name(n)+", "+assemble(n.right)+"⟩":"True.intro";}
  lines.push("private theorem checked_rows :","    CheckedRows rankTree sixCyclePredecessors := by","  exact "+assemble(tree));
  const old="private theorem checked_rows :\n    CheckedRows rankTree sixCyclePredecessors := by\n  unfold CheckedRows\n  decide";
  if(original.split(old).length!==2)throw Error("old block");
  const block=lines.join("\n"),source=original.replace(old,block);
  return{source,old_block:old,new_block:block,rows:rows.map(n=>({id:n.id,key:n.key,word:n.word,rank:n.rank})),check_count:rows.length,diagnostic_check_count:lines.filter(s=>s.startsWith("#check")).length,reverse_exact:source.replace(block,old)===original};
}
