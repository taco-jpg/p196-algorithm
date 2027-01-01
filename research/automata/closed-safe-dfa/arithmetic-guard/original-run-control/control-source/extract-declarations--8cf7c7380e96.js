function(raw){
 const re=/^(private )?(def|theorem|structure|inductive) ([A-Za-z_][A-Za-z_0-9]*)/gm;
 const matches=[...raw.matchAll(re)],out=[];
 for(let i=0;i<matches.length;i++){
  const m=matches[i],next=i+1<matches.length?matches[i+1].index:raw.length;let end=next;
  const segment=raw.slice(m.index,next);
  const cuts=[segment.indexOf("\n#print axioms "),segment.indexOf("\nend ")].filter(n=>n>=0);if(cuts.length)end=m.index+Math.min(...cuts);
  let text=raw.slice(m.index,end).trimEnd();
  text=text.replace(/\n\s*\/--[\s\S]*?-\.\s*$/,"");
  const comment=text.lastIndexOf("\n/--");if(comment>=0&&text.slice(comment).trimEnd().endsWith("-/"))text=text.slice(0,comment).trimEnd();
  end=m.index+text.length;
  const p=text.indexOf(":=");
  out.push({name:m[3],kind:m[2],private:!!m[1],start_utf16:m.index,end_utf16:end,header:p>=0?text.slice(0,p).trimEnd():text,exact_text:text});
 }
 return out;
}
