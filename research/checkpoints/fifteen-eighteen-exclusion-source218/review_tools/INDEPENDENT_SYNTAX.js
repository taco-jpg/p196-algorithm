
function q18Decl(text,name){
 const re=new RegExp("^(?:private\\s+)?(?:theorem|def)\\s+"+name+"\\b","m"),m=re.exec(text);
 if(!m)throw Error("Missing declaration "+name);
 const start=m.index,rest=text.slice(start);
 const next=/\n(?:private\s+)?(?:theorem|def)\s+[A-Za-z_]/.exec(rest.slice(1));
 let end=next?next.index+1:rest.length;
 for(const marker of ["\n#check ","\n#print axioms ","\nend "]){
  const at=rest.indexOf(marker);if(at>=0&&at<end)end=at;
 }
 return rest.slice(0,end).trim();
}
function q18Match(s,start){
 const close={"(":")","[":"]","{":"}"},stack=[close[s[start]]];
 if(!stack[0])throw Error("Opening delimiter");
 for(let i=start+1;i<s.length;i++){
  const ch=s[i];if(close[ch])stack.push(close[ch]);
  else if(")]}".includes(ch)){if(ch!==stack.pop())throw Error("Mismatched delimiter");if(!stack.length)return i;}
 }
 throw Error("Unclosed delimiter");
}
function q18Sig(text,name,auditTarget){
 const block=q18Decl(text,name);
 const start=new RegExp("^(?:private\\s+)?(?:theorem|def)\\s+"+name+"\\b").exec(block)[0].length;
 let end;
 if(auditTarget){const marker=":=\n  "+auditTarget;end=block.lastIndexOf(marker);if(end<0)throw Error("Exact literal application boundary "+name);}
 else end=block.indexOf(":= by");
 if(end<0)end=block.indexOf(":=");
 if(end<0)throw Error("Declaration body "+name);
 const header=block.slice(0,end).trim(),groups=[];let pos=start;
 while(/\s/.test(header[pos]||""))pos++;
 while("([{".includes(header[pos]||"!")){
  const q=q18Match(header,pos);groups.push(header.slice(pos,q+1));pos=q+1;while(/\s/.test(header[pos]||""))pos++;
 }
 if(header[pos]!==":")throw Error("Telescope separator "+name);
 const result=header.slice(pos+1).trim();
 const binders=groups.map(g=>{const s=g.slice(1,-1),k=s.indexOf(":");if(k<0)throw Error("Binder colon");return {names:s.slice(0,k).trim().split(/\s+/),type:s.slice(k+1).trim(),raw:g};});
 return {name,block,header,groups,binders,args:binders.flatMap(x=>x.names),result,body:block.slice(end+2).trim()};
}
function q18Compact(s){let x=s,old;do{old=x;x=x.replace(/\(\s*([A-Za-z_][A-Za-z0-9_'.]*|[0-9]+)\s*\)/g,"$1");}while(x!==old);return (x.match(/[\p{ID_Start}_][\p{ID_Continue}_'.]*|[0-9]+|:=|[^\s]/gu)||[]).join(" ");}
function q18Outer(s){let x=s.trim();while(x[0]==="("&&q18Match(x,0)===x.length-1)x=x.slice(1,-1).trim();return x;}
function q18Split(s,op){
 const x=q18Outer(s),close={"(":")","[":"]","{":"}"},stack=[];
 for(let i=0;i<x.length;i++){const ch=x[i];if(close[ch])stack.push(close[ch]);else if(")]}".includes(ch)){if(ch!==stack.pop())throw Error("Split delimiter");}else if(!stack.length&&x.slice(i,i+op.length)===op)return [x.slice(0,i).trim(),x.slice(i+op.length).trim()];}
 throw Error("No top "+op);
}
function q18Exists(s){
 const x=q18Outer(s);if(!x.startsWith("∃"))throw Error("Expected existential");
 const k=x.indexOf(",");if(k<0)throw Error("Existential comma");
 return {binders:x.slice(1,k).trim(),body:x.slice(k+1).trim()};
}
