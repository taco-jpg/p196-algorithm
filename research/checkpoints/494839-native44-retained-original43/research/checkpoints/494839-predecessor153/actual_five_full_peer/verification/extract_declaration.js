function extractDeclaration(text,name){
 const esc=name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
 const re=new RegExp("^(?:(private|protected)\\s+)?(theorem|def|abbrev|structure|inductive)\\s+"+esc+"(?=\\s|\\(|:)","m");
 const m=re.exec(text);if(!m)throw Error("Missing declaration "+name);
 const rest=text.slice(m.index),tail=rest.slice(m[0].length);
 const next=tail.search(/\n(?:(?:(?:private|protected)\s+)?(?:theorem|def|abbrev|structure|inductive|elab)\s|#print\s|end\s)/);
 let full=(next<0?rest:rest.slice(0,m[0].length+next)).trimEnd();
 while(full.endsWith("-/")){const p=full.lastIndexOf("\n/--");if(p<0)break;full=full.slice(0,p).trimEnd();}
 let at=full.indexOf(" :=");const branches=full.indexOf("\n  |"),where=full.indexOf(" where");
 if(branches>=0&&(at<0||branches<at))at=branches;
 if(where>=0&&(at<0||where<at))at=where;
 if(at<0)at=full.length;
 const type=full.slice(0,at).trimEnd();let start=at;
 if(full.slice(at,at+3)===" :="){start=at+3;while(/\s/.test(full[start]??""))start++;}
 const body=full.slice(start);
 return {name,kind:m[2],private:!!m[1],full,type,body,separator:full.slice(type.length,start),source_offset:m.index};
}
