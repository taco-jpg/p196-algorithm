function exactDeclarations(t,module,path,ck){
 const H=eval("("+load("semantic_hashing_source")+")")(); const sourcePin=H.pin(t);
 const starts=[...t.matchAll(/^(?:(private) )?(theorem|lemma|def|abbrev|structure|inductive) ([A-Za-z0-9_]+)\b/gm)],out=[],ns=t.match(/^namespace (\S+)/m)?.[1];
 for(let j=0;j<starts.length;j++){
  const m=starts[j],end=j+1<starts.length?starts[j+1].index:t.length;
  let tail=t.slice(m.index,end),stop=tail.search(/^(?:\/--|\/-!|#print axioms |end )/m);if(stop>=0)tail=tail.slice(0,stop);
  const full=tail.trimEnd()+"\n",kind=m[2],name=m[3];let k,sep;
  if((kind==="def"||kind==="abbrev")&&full.includes("\n  |")&&(full.indexOf(":=")<0||full.indexOf("\n  |")<full.indexOf(":="))){k=full.indexOf("\n  |");sep="\n";}
  else if(kind==="structure"||kind==="inductive"){k=full.indexOf(" where");sep=" where";}
  else if((kind==="theorem"||kind==="lemma")&&full.includes(":= by\n")){k=full.indexOf(":= by\n");sep=":=";}
  else{k=full.indexOf(":=");sep=":=";}
  if(k<0)throw Error("missing declaration separator "+module+"."+name);
  const type=full.slice(0,k),body=full.slice(k+sep.length);
  ck("reconstruct."+module+"."+name,type+sep+body===full);
  ck("interval."+module+"."+name,t.slice(m.index,m.index+full.length)===full);
  out.push({name,kind,private:!!m[1],module,namespace:ns,qualified_name:ns+"."+name,source:sourcePin,source_file:path,start_byte:H.pin(t.slice(0,m.index)).bytes,end_byte:H.pin(t.slice(0,m.index+full.length)).bytes,full,type,separator:sep,body,full_pin:H.pin(full),type_pin:H.pin(type),body_pin:H.pin(body)});
 }
 return out;
}
