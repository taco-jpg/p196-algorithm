function parseLeanDeclarations(text,H){
const starts=[...text.matchAll(/^(private\s+)?(def|theorem|inductive)\s+([A-Za-z0-9_]+)\b/gm)].map(m=>({private:!!m[1],kind:m[2],name:m[3],start:m.index}));
return starts.map((d,j)=>{
 let end=starts[j+1]?.start??text.length;
 for(const rx of [/^#print\b/gm,/^end\b/gm,/^\/--/gm]){rx.lastIndex=d.start;const m=rx.exec(text);if(m&&m.index>d.start&&m.index<end)end=m.index;}
 while(end>d.start&&/\s/.test(text[end-1]))end--;
 const full=text.slice(d.start,end),eq=full.indexOf(":="),pattern=full.indexOf("\n  |");
 let split,separator,body;
 if(d.kind==="inductive"){split=full.indexOf(" where");separator=" where";body=full.slice(split+6);}
 else if(eq>=0&&(pattern<0||eq<pattern)){split=eq;while(split>0&&/[ \t]/.test(full[split-1]))split--;separator=full.slice(split,eq+2);body=full.slice(eq+2);}
 else if(pattern>=0){split=pattern;separator="\n";body=full.slice(pattern+1);}
 else throw Error("unsupported declaration "+d.name);
 const type=full.slice(0,split);
 if(type+separator+body!==full)throw Error("declaration split "+d.name);
 return {...d,source_start_utf8:H.utf8(text.slice(0,d.start)).length,source_end_utf8:H.utf8(text.slice(0,end)).length,end,full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
});
}
