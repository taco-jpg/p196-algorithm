
function q16Norm(text,u){
 let x=text;
 for(let pass=0;pass<200;pass++){
  let changed=false;
  for(let i=0;i<x.length;i++){
   if(x[i]!=="(")continue;
   let j=i+1;while(/\s/.test(x[j]||""))j++;
   if(x[j]!=="(")continue;
   const end=u.q18Match(x,i),innerEnd=u.q18Match(x,j);
   if(x.slice(innerEnd+1,end).trim()===""){
    x=x.slice(0,i)+x.slice(i+1,end)+x.slice(end+1);changed=true;break;
   }
  }
  if(!changed)return u.q18Compact(x);
 }
 throw Error("Redundant grouping bound");
}
