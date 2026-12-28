function reviewHelpers(parse){
 const canon=s=>s.replace(/\s+/g,"");
 function outer(s){s=s.trim();for(;;){if(s[0]!=="("||s.at(-1)!==")")return s;let d=0,whole=true;for(let i=0;i<s.length-1;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){whole=false;break;}}if(!whole)return s;s=s.slice(1,-1).trim();}}
 function split(s,sep){s=outer(s);let d=0,start=0,a=[];for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(s[i]===sep&&d===0){a.push(s.slice(start,i).trim());start=i+1;}}a.push(s.slice(start).trim());return a;}
 function firstConj(s){let a=split(s,"∧");if(a.length<2)throw Error("No outer conjunction");return [a[0],a.slice(1).join(" ∧ ")];}
 function exists(s,name){s=outer(s);let r=new RegExp("^∃\\s*"+name+"\\s*,\\s*");if(!r.test(s))throw Error("Missing same witness "+name);return s.replace(r,"");}
 function defBody(src,name){const re=new RegExp("^def\\s+"+name+"\\b[\\s\\S]*?:=\\s*([\\s\\S]*?)(?=\\n(?:private\\s+)?(?:def|theorem|lemma)\\b|\\nend\\b)","m");let m=src.match(re);if(!m)throw Error("Definition "+name);return m[1].trim();}
 function atom(s,i){while(/\s/.test(s[i]||"")&&i<s.length)i++;const start=i;if(s[i]==="("){let d=0;do{if(s[i]==="(")d++;if(s[i]===")")d--;i++;}while(d>0&&i<s.length);if(d)throw Error("Unbalanced atom");return {value:s.slice(start,i),end:i};}let m=s.slice(i).match(/^[A-Za-z_][A-Za-z_0-9']*|^[0-9]+/);if(!m)throw Error("Atom at "+s.slice(i,i+50));return{value:m[0],end:i+m[0].length};}
 function expand(input,templates){let s=input;const names=Object.keys(templates).sort((a,b)=>b.length-a.length),re=new RegExp("\\b("+names.join("|")+")\\b","g");for(let iter=0;iter<30;iter++){let changed=false;s=s.replace(re,(name,_,offset,whole)=>name);let parts=[],last=0;re.lastIndex=0;let m;while((m=re.exec(s))){const n=m[0],t=templates[n];if(m.index<last)continue;let pos=m.index+n.length,args={};for(const a of t.args){const at=atom(s,pos);args[a]=at.value;pos=at.end;}let body=t.body.replace(/\b[A-Za-z_][A-Za-z_0-9']*\b/g,v=>Object.prototype.hasOwnProperty.call(args,v)?args[v]:v);parts.push(s.slice(last,m.index),"("+body+")");last=pos;re.lastIndex=pos;changed=true;}if(!changed)return s;parts.push(s.slice(last));s=parts.join("");}throw Error("Expansion did not terminate");}
 function wrappers(newSrc,newName,oldSrc,oldName,check,label){
 const n=parse(newSrc,newName),o=parse(oldSrc,oldName),na=split(n.conclusion,"→"),oa=split(o.conclusion,"→");
 check(label+" exact telescope",canon(n.telescope)===canon(o.telescope));
 check(label+" exact leading guards",JSON.stringify(na.slice(0,-1).map(canon))===JSON.stringify(oa.slice(0,-1).map(canon)));
 const [nl,nr]=firstConj(na.at(-1));
 check(label+" entire previous conclusion retained",canon(outer(nl))===canon(outer(oa.at(-1))));
 const [,orr]=firstConj(oa.at(-1)),ng=split(nr,"→"),og=split(orr,"→");
 check(label+" exact later guards",JSON.stringify(ng.slice(0,-1).map(canon))===JSON.stringify(og.slice(0,-1).map(canon)));
 const oldJ=exists(og.at(-1),"j"),newJ=exists(ng.at(-1),"j"),[inheritedJ,newBranch]=firstConj(newJ);
 check(label+" SAME j whole witness retained",canon(outer(inheritedJ))===canon(outer(oldJ)));
 const [,oldBranch]=firstConj(oldJ),nb=split(newBranch,"→"),ob=split(oldBranch,"→");
 check(label+" exact three branch guards",nb.length===4&&ob.length===4&&JSON.stringify(nb.slice(0,-1).map(canon))===JSON.stringify(ob.slice(0,-1).map(canon)));
 const oldE=exists(ob.at(-1),"exit"),newE=exists(nb.at(-1),"exit"),[inheritedE,property]=firstConj(newE);
 check(label+" SAME exit entire old data retained",canon(outer(inheritedE))===canon(outer(oldE)));
 return {property,arity:n.arity,leading:na.length-1,later:ng.length-1,source:n};
 }
 return{canon,outer,split,firstConj,exists,defBody,atom,expand,wrappers};
}
