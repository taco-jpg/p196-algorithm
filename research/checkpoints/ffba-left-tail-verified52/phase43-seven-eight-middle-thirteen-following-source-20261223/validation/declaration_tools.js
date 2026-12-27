function declTools(){
 const decl=(s,n)=>{const m=new RegExp("^(?:private )?(?:theorem|def|abbrev) "+n+"\\b","m").exec(s);if(!m)throw Error("missing "+n);const e=s.indexOf("\n\n",m.index);return s.slice(m.index,e<0?undefined:e);};
 const result=(s,n)=>{const d=decl(s,n),end=d.indexOf(":=");if(end<0)throw Error("no body");const h=d.slice(0,end);let dep=0;for(let i=h.indexOf(n)+n.length;i<h.length;i++){const c=h[i];if("([{".includes(c))dep++;if(")]}".includes(c))dep--;if(c===":"&&dep===0)return h.slice(i+1).trim();}throw Error("no result");};
 const strip=s=>{s=s.trim();let again=true;while(again&&s[0]==="("){again=false;let d=0;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){if(i===s.length-1){s=s.slice(1,-1).trim();again=true;}break;}}}return s;};
 const topAnd=s=>{s=strip(s);let d=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;if(")]}".includes(s[i]))d--;if(s[i]==="∧"&&d===0)return[s.slice(0,i).trim(),s.slice(i+1).trim()];}throw Error("no top conjunction");};
 const norm=s=>strip(s).replace(/\s+/g,"");
 return{decl,result,strip,topAnd,norm};
}
