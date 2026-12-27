function extractLean(text,source,module,path){
 const H=eval("("+load("fresh18_integrity_typed_source")+")")();
 const starts=[...text.matchAll(/^(?:(private|protected|noncomputable) )?(def|abbrev|theorem|lemma|structure)\s+([^\s(:]+)/gm)];
 const out=[];
 for(let i=0;i<starts.length;i++){
   const m=starts[i],start=m.index; let end=i+1<starts.length?starts[i+1].index:text.length;
   const tail=text.slice(start,end);
   const cuts=[...tail.matchAll(/\n(?=\/--|\/-!|#print|end\b|namespace\b|set_option\b)/g)].map(x=>start+x.index);
   if(cuts.length)end=Math.min(end,...cuts);
   let full=text.slice(start,end).trimEnd(); end=start+full.length;
   let pos=-1;
   if(m[2]==="theorem"||m[2]==="lemma"){ const sep=/\s:=\s*by\b/.exec(full); if(sep)pos=sep.index+sep[0].indexOf(":="); else pos=full.indexOf(":=");}
   else if(m[2]!=="structure")pos=full.indexOf(":=");
   const type=pos<0?full:full.slice(0,pos),separator=pos<0?"":":=",body=pos<0?"":full.slice(pos+2);
   const stack=[]; for(const line of text.slice(0,start).split("\n")){
     const ns=/^namespace\s+(.+)$/.exec(line); if(ns)stack.push(ns[1].trim());
     else if(/^end(?:\s|$)/.test(line))stack.pop();
   }
   const namespace=stack.join(".");
   out.push({name:m[3],kind:m[2],private:m[1]==="private",module,namespace,
      qualified_name:namespace+"."+m[3],source,source_file:path,
      start_byte:H.utf8(text.slice(0,start)).length,end_byte:H.utf8(text.slice(0,end)).length,
      full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)});
 }
 return out;
}
