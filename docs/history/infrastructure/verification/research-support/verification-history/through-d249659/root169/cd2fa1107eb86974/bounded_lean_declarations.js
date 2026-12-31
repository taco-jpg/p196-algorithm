
function norm(s){return s.replace(/\s+/g,"").trim();}
function decl(s,kind,name){
 const modifiers="(?:(?:private|protected|noncomputable|unsafe)\\s+)*";
 const re=new RegExp("^"+modifiers+kind+" "+name+"\\b","m"),m=re.exec(s);if(!m)throw Error("missing "+name);
 const start=m.index,tail=s.slice(start),next=/\n(?:(?:(?:private|protected|noncomputable|unsafe)\s+)*(?:def|theorem|lemma|abbrev|opaque|axiom|instance)\s|end\s)/.exec(tail);
 return next?tail.slice(0,next.index).trim():tail.trim();
}
function body(d){const k=d.indexOf(": Prop :=");if(k<0)throw Error("noProp");return d.slice(k+9).trim();}
function stripParens(s){s=s.trim();while(s[0]==="("){let dep=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")dep++;else if(s[i]===")")dep--;if(dep===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}
function splitAnd(s){const out=[];let d=0,last=0;for(let i=0;i<s.length;i++){if("([⟨{".includes(s[i]))d++;if(")]⟩}".includes(s[i]))d--;if(s[i]==="∧"&&d===0){out.push(s.slice(last,i).trim());last=i+1;}}out.push(s.slice(last).trim());return out;}
function examples(s){return s.split(/^example\b/m).slice(1).map(x=>x.split(/^#print /m)[0].trim());}
function signature(s,name){const d=decl(s,"theorem",name);return d.slice(d.indexOf("\n")+1,d.indexOf(":= by")).trim();}
return {norm,decl,body,stripParens,splitAnd,examples,signature};
