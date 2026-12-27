function extractExactLeanRecord(file,module,name,H){
 const starts=[...file.text.matchAll(/^(?:private )?(def|abbrev|theorem|structure|inductive)\s+([A-Za-z0-9_«»]+)/gm)];
 const candidates=starts.map((m,i)=>({m,i})).filter(x=>x.m[2]===name);
 if(candidates.length!==1)throw Error("Nonunique declaration "+module+"."+name);
 const {m,i}=candidates[0];let end=i+1<starts.length?starts[i+1].index:file.text.length;
 let piece=file.text.slice(m.index,end),cut=piece.search(/\n(?:\/--|\/-|#print|end )/);
 if(cut>=0)end=m.index+cut;while(end>m.index&&/\s/.test(file.text[end-1]))end--;
 const full=file.text.slice(m.index,end);let type,separator,body;
 const sep=full.indexOf(" :="),equation=full.indexOf("\n  |");
 if(equation>=0&&(sep<0||equation<sep)){type=full.slice(0,equation);separator="\n";body=full.slice(equation+1);}
 else if(sep>=0){type=full.slice(0,sep);separator=" :=";body=full.slice(sep+3);}
 else if(full.includes(" where\n")){const j=full.indexOf(" where\n");type=full.slice(0,j);separator=" where\n";body=full.slice(j+7);}
 else {const j=full.indexOf("\n");if(j<0)throw Error("Unsupported declaration "+name);type=full.slice(0,j);separator="\n";body=full.slice(j+1);}
 const namespaces=[...file.text.slice(0,m.index).matchAll(/^namespace\s+([A-Za-z0-9_.]+)/gm)].map(x=>x[1]);
 return {kind:m[1],name,module,namespace:namespaces.at(-1),source:file.pin,start_byte:H.utf8(file.text.slice(0,m.index)).length,end_byte:H.utf8(file.text.slice(0,end)).length,full,type,separator,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)};
}
