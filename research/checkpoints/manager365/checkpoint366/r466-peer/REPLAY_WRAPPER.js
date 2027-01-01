"use strict";
return function replaySavedChecker(checker,I){
 const NativeFunction=Function,hashFactorySource=JSON.parse(I.HELPERS).H,cache=new Map();
 const stats={factory_wrapped:0,hash_calls:0,hash_computations:0,cache_hits:0};
 function CheckedFunction(...args){
  const f=NativeFunction(...args);
  if(args.length===1&&args[0]===hashFactorySource){
   return function(...factoryArgs){
    const h=f(...factoryArgs),original=h.ident;
    stats.factory_wrapped++;
    return {...h,ident:function(s){
     stats.hash_calls++;
     if(typeof s!=="string")return original(s);
     if(cache.has(s)){stats.cache_hits++;return {...cache.get(s)};}
     const result=original(s);stats.hash_computations++;cache.set(s,{...result});return result;
    }};
   };
  }
  return f;
 }
 const check=NativeFunction("Function",checker)(CheckedFunction);
 const report=check(I);
 return{report,stats,qualification:"The saved checker text and every input byte are unchanged. Only repeated calls of its exact deterministic H.ident factory are transparently memoized by full string value; every distinct hash is computed by the original implementation. All assertions execute. This is SOURCE/DATA replay, not Lean."};
};