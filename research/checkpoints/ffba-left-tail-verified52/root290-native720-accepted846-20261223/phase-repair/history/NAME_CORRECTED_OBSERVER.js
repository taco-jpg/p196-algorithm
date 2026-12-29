function literalLeanDeclaration(text,name){
 const escaped=name.replace(/[.*+?^\x24{}()|[\]\\]/g,"\\$&");
 const re=new RegExp("^(?:@\\[[^\\n]*\\]\\s*)*(?:(?:private|protected|noncomputable|unsafe)\\s+)*(theorem|lemma|def|abbrev|opaque|inductive|structure)\\s+"+escaped+"(?=[:\\s(]|\\.\\{)","gm");
 const hits=Array.from(text.matchAll(re));if(hits.length!==1)throw Error("Exact declaration count "+name+":"+hits.length);
 const start=hits[0].index,tail=text.slice(start+hits[0][0].length);
 const boundary=/^(?:(?:@\[[^\n]*\]\s*)*(?:(?:private|protected|noncomputable|unsafe)\s+)*(?:theorem|lemma|def|abbrev|opaque|inductive|structure)\s|namespace\s|end(?:\s|$)|section(?:\s|$)|variable\s|open\s|set_option\s|attribute\s|#print\s|\/--|\/-!)/m;
 const next=tail.search(boundary),end=next<0?text.length:start+hits[0][0].length+next;
 const literal=text.slice(start,end).trimEnd();
 const headEnd=literal.search(/\s:=|\swhere\b|\n\s*\|/);
 return {name,kind:hits[0][1],source_offset_utf16:start,text:literal,header:headEnd<0?literal:literal.slice(0,headEnd)};
}
