function decl(t,name){
 const esc=name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
 const re=new RegExp("^(?:(?:private|protected) )?(theorem|lemma|def|abbrev) "+esc+"\\b","m"),m=re.exec(t);
 if(!m)throw Error("Missing declaration "+name);
 const end=t.indexOf("\n\n",m.index),full=t.slice(m.index,end<0?t.length:end);
 return {name,kind:m[1],full,header:["theorem","lemma"].includes(m[1])?full.slice(0,full.indexOf(":=")).trim():full};
}
