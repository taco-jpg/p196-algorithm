function declBlock(text,name){
  const esc=name.replace(/[.*+?^$\x7b\x7d()|[\]\\]/g,"\\$&");
  const re=new RegExp("^(?:(?:private|protected|noncomputable)\\s+)?(?:def|abbrev|theorem|lemma|inductive|structure)\\s+"+esc+"(?=\\s|\\()","m");
  const m=re.exec(text);if(!m)throw Error("missing declaration "+name);
  const nx=/^(?:def |abbrev |theorem |lemma |inductive |structure |private |protected |noncomputable |#print|end(?:\s|$)|\/--|set_option |open |namespace |import )/gm;
  nx.lastIndex=m.index+1;const e=nx.exec(text),full=text.slice(m.index,e?e.index:text.length).trimEnd();
  let cut=-1,sep="";
  if(/^(?:(?:private|protected)\s+)?(?:theorem|lemma)\s/.test(full)){
    const proof=/:=\s*by(?:\s|$)/.exec(full);
    if(proof){cut=proof.index;sep=":=";}
  }
  if(cut<0&&/^(?:structure|inductive)\s/.test(full)&&full.includes(" where")){
    cut=full.indexOf(" where");sep=" where";
  }
  if(cut<0&&full.includes(":=")){cut=full.indexOf(":=");sep=":=";}
  if(cut<0&&full.includes("\n  |")){cut=full.indexOf("\n  |");sep="\n";}
  if(cut<0)throw Error("unsupported separator "+name);
  const type=full.slice(0,cut),body=full.slice(cut+sep.length);
  return{name,full,type,separator:sep,body,char_start:m.index,char_end:m.index+full.length};
}
function apiRecord(doc,name,qualified,role,H){
 const d=declBlock(doc.text,name);
 return{...d,qualified_name:qualified,module:doc.module,source_file:doc.path,source:doc.pin,role,
 start_byte:H.utf8(doc.text.slice(0,d.char_start)).length,end_byte:H.utf8(doc.text.slice(0,d.char_end)).length,
 full_pin:H.pin(d.full),type_pin:H.pin(d.type),body_pin:H.pin(d.body)};
}
