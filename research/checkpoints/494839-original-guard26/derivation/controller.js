function deriveGuard26Controller(i){
 let s=i.before;const operations=[];
 const one=(a,b,label)=>{const p=s.indexOf(a);if(p<0||s.indexOf(a,p+1)>=0)throw Error("Unique region "+label);operations.push({offset_utf16:p,before:a,after:b,label});s=s.slice(0,p)+b+s.slice(p+a.length);};
 const oldHeader=s.slice(0,s.indexOf("def require("));let header=oldHeader;
 header=header.replace("Copy38 saved qualified providers; compile seven sources and88 imported public types.","Copy39 saved qualified providers; compile six sources and78 imported public types.");
 header=header.replaceAll("guard25","guard26");
 header=header.replace('PLAN_STATUS="ROOT_FROZEN_ORIGINAL_GUARD_FRESH_CACHE"','PLAN_STATUS="DISABLED_AWAITING_ROOT_FREEZE"');
 header=header.replace(/^MANIFEST_PIN=.*$/m,"MANIFEST_PIN="+JSON.stringify(i.manifest));
 header=header.replace(/^AUTHORITY_PIN=.*$/m,"AUTHORITY_PIN="+JSON.stringify(i.authority));
 one(oldHeader,header,"Disabled current constants and exact manifest authority");
 one("original-guard25-ACTIVATE.json","original-guard26-ACTIVATE.json","Current activation file only");
 one(i.oldValidation,i.validation,"Current exact six-source and saved39 validation");
 one(i.oldHelper,i.combinedHelper,"Literal saved38 plus additive savedRunPairing copy");
 one(i.oldFinalizer,i.finalizer,"Current exact omission and fully emitted retention join");
 one(i.oldMain,i.main,"Six-source dependency gate after saved39 restoration");
 return{source:s,operations};
}
