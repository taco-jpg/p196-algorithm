// Source-text utility only; the caller supplies the byte/pin helper H. No Lean evaluation.
function parseDeclarations(f){
 const re=/^(def|structure|theorem) ([A-Za-z_][A-Za-z_0-9]*)/gm;
 const out=[];let m;
 while((m=re.exec(f.text))){
  const start=m.index,tail=f.text.slice(start);
  const endMatch=/\n(?=(?:def|structure|theorem|#print|end )|\/--)/.exec(tail.slice(1));
  const end=endMatch?start+1+endMatch.index+1:f.text.length;
  const full=f.text.slice(start,end);
  const prefix=f.text.slice(0,start), ns=[...prefix.matchAll(/^namespace ([^\n]+)$/gm)].at(-1)?.[1];
  let boundary,sep;
  if(m[1]==="theorem"){boundary=full.indexOf(":= by");sep=":=";}
  else if(m[1]==="structure"){boundary=full.indexOf(" where\n");sep=" where\n";}
  else {boundary=full.indexOf(":=");sep=":=";}
  if(boundary<0)throw Error("Missing declaration boundary "+m[2]);
  const type=full.slice(0,boundary),body=full.slice(boundary+sep.length);
  out.push({name:m[2],qualified_name:ns+"."+m[2],kind:m[1],module:f.module,source:f.pin,path:f.path,
    start_byte:H.utf8(prefix).length,end_byte:H.utf8(f.text.slice(0,end)).length,
    full,type,separator:sep,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)});
 }
 return out;
}
