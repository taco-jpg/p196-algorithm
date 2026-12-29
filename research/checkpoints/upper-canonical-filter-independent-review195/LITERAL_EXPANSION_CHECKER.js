function expandU14Header(text,templates) {
 const toks=s=>s.match(/[A-Za-z_][A-Za-z0-9_'.]*|\d+|[^\s]/gu)||[];
 const table=Object.fromEntries(Object.entries(templates).map(([k,v])=>[k,{args:v.args,body:toks(v.body)}]));
 let expansions=0;
 function expand(ts,depth=0){if(depth>80)throw Error("Expansion depth");const out=[];for(let i=0;i<ts.length;i++){
   const t=table[ts[i]];if(!t){out.push(ts[i]);continue;}
   const args=[];let p=i+1;
   for(let n=0;n<t.args.length;n++){
     if(p>=ts.length)throw Error("Incomplete application "+ts[i]);
     const start=p;
     if(ts[p]==="("){let d=1;p++;while(p<ts.length&&d){if(ts[p]==="(")d++;else if(ts[p]===")")d--;p++;}if(d)throw Error("Unbalanced argument");}
     else p++;
     args.push(ts.slice(start,p));
   }
   const subst=Object.fromEntries(t.args.map((x,n)=>[x,args[n]]));
   const filled=t.body.flatMap(x=>Object.hasOwn(subst,x)?subst[x]:[x]);
   out.push("(",...expand(filled,depth+1),")");i=p-1;expansions++;
 }return out;}
 return{tokens:expand(toks(text)),expansions};
}