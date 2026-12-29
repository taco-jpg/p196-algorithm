
function q16Definitions(f,u){
 const maps=[
 ["FifteenNineEntry","accepted207"],
 ["Matched","nineMatched"],["LowerMismatch","ancestor"],["UpperMismatch","ancestor"],
 ["HeadTenTransient","positive"],["HeadTenTransientStep","positive"],
 ["UpperLow110High01Frame","core"],["UpperLow110High01ExitPorts","core"],
 ["UpperLow110High01ReturnAt","core"],["FifteenSixteenFirstReturn","core"]
 ];
 const defs={};
 for(const[name,key]of maps){
  const s=u.q18Sig(f[key],name);
  defs[name]={name,args:s.args,original_body:s.body,body:name==="FifteenSixteenFirstReturn"?s.body.replace(/\bfinish\b/g,"runFinish").replace(/\bbase\b/g,"runBase"):s.body,header:s.header};
 }
 return defs;
}
function q16Instantiate(body,args,values){
 const map=Object.fromEntries(args.map((a,i)=>[a,values[i]]));
 const re=new RegExp("\\b("+args.join("|")+")\\b","g");
 return body.replace(re,x=>"("+map[x]+")");
}
function q16Expand(text,defs,u){
 let x=text;const names=Object.keys(defs).sort((a,b)=>b.length-a.length);
 const re=new RegExp("\\b("+names.join("|")+")\\b");
 const operations=[];
 for(let iteration=0;iteration<500;iteration++){
  const m=re.exec(x);if(!m)return {text:x,operations};
  const d=defs[m[1]],values=[];let pos=m.index+m[0].length;
  for(const a of d.args){
   while(/\s/.test(x[pos]||""))pos++;
   let end;
   if("([{".includes(x[pos]||"!"))end=u.q18Match(x,pos)+1;
   else {const atom=/^[A-Za-z_][A-Za-z0-9_'.]*|^[0-9]+/.exec(x.slice(pos));if(!atom)throw Error("Application argument "+d.name+" "+a+" at "+pos);end=pos+atom[0].length;}
   values.push(u.q18Outer(x.slice(pos,end)));pos=end;
  }
  const before=x.slice(m.index,pos),after="("+q16Instantiate(d.body,d.args,values)+")";
  operations.push({definition:d.name,values,before,after});
  x=x.slice(0,m.index)+after+x.slice(pos);
 }
 throw Error("Definition expansion limit");
}
