
function leanTokens(s) {
  const out=[]; let i=0;
  while(i<s.length) {
    if(/\s/u.test(s[i])) {i++;continue;}
    if(s.slice(i,i+2)==="--") {let e=s.indexOf("\n",i+2);i=e<0?s.length:e+1;continue;}
    if(s.slice(i,i+2)==="/-") {let d=1;i+=2;while(d&&i<s.length){if(s.slice(i,i+2)==="/-"){d++;i+=2;}else if(s.slice(i,i+2)==="-/"){d--;i+=2;}else i++;}if(d)throw Error("unclosed comment");continue;}
    if(s[i]==='"') {let j=i+1;for(;j<s.length;j++){if(s[j]==="\\"){j++;continue;}if(s[j]==='"'){j++;break;}}out.push(s.slice(i,j));i=j;continue;}
    const m=/^[\p{L}_][\p{L}\p{N}_'.]*|^[0-9]+|^:=|^=>|^->|^<-/u.exec(s.slice(i));
    if(m){out.push(m[0]);i+=m[0].length;}else {out.push(s[i]);i++;}
  }
  return out;
}
function eqTokens(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function levelIndices(ts,needle){
 const out=[];let stack=[];const pair={")":"(","]":"[","}":"{","⟩":"⟨"};
 for(let i=0;i<ts.length;i++){
  const t=ts[i];if(["(","[","{","⟨"].includes(t))stack.push(t);
  else if(pair[t]){if(stack.pop()!==pair[t])throw Error("unbalanced "+i);}
  else if(!stack.length&&t===needle)out.push(i);
 }if(stack.length)throw Error("unclosed delimiters");return out;
}
function stripOuter(ts){
 let out=ts.slice();
 for(;;){if(out[0]!=="("||out.at(-1)!==")")break;let n=0,closes=-1;for(let i=0;i<out.length;i++){if(out[i]==="(")n++;else if(out[i]===")")n--;if(n===0){closes=i;break;}}if(closes!==out.length-1)break;out=out.slice(1,-1);}
 return out;
}
function splitAtLevel(ts,op){
 const t=stripOuter(ts),ps=levelIndices(t,op),out=[];let a=0;
 for(const p of ps){out.push(t.slice(a,p));a=p+1;}out.push(t.slice(a));return out;
}
function declaration(s,name){
 const re=new RegExp("^(?:private\\s+)?(?:theorem|def)\\s+"+name+"\\b","m"),m=re.exec(s);if(!m)throw Error("declaration absent "+name);
 const rest=s.slice(m.index),tail=/\n(?=(?:private\s+)?(?:theorem|def)\s|#check|#print|end\s)/.exec(rest),raw=rest.slice(0,tail?tail.index:rest.length);
 const ts=leanTokens(raw),ni=ts.indexOf(name),colon=levelIndices(ts,":")[0],assign=levelIndices(ts,":=")[0];
 if(!(ni>=0&&colon>ni&&assign>colon))throw Error("bad declaration boundaries "+name);
 const args=ts.slice(ni+1,colon),binderNames=[];let p=0;
 while(p<args.length){
  if(!["(","{","["].includes(args[p]))throw Error("unexpected binder token "+args[p]);
  const open=args[p],close={"(":")","{":"}","[":"]"}[open];let d=1,j=p+1;
  for(;j<args.length;j++){if(args[j]===open)d++;if(args[j]===close)d--;if(!d)break;}
  const inn=args.slice(p+1,j),ci=levelIndices(inn,":")[0];if(ci===undefined)throw Error("binder colon");
  binderNames.push(...inn.slice(0,ci));p=j+1;
 }
 return {name,raw,args,binderNames,arity:binderNames.length,type:ts.slice(colon+1,assign),body:ts.slice(assign+1),tokens:ts};
}
function existsParts(ts){
 const t=stripOuter(ts);if(t[0]!=="∃")throw Error("expected exists");
 const i=levelIndices(t,",")[0];if(i===undefined)throw Error("exists comma");
 return {binders:t.slice(1,i),body:t.slice(i+1)};
}
function replaceExactTokens(ts,needle,replacement){
 let count=0,out=[];
 for(let i=0;i<ts.length;){if(eqTokens(ts.slice(i,i+needle.length),needle)){out.push(...replacement);i+=needle.length;count++;}else out.push(ts[i++]);}
 return {tokens:out,count};
}
({leanTokens,eqTokens,levelIndices,stripOuter,splitAtLevel,declaration,existsParts,replaceExactTokens});
