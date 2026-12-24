function buildPrefix1741359(states, frames, normSource, advanceSource, oldFamilies, oldBasicSource) {
 const ns="N228RootPrefix1741359", root="P196."+ns;
 const norm=new Function("return ("+normSource+");")();
 const step=new Function("norm","return ("+advanceSource+");")(norm);
 const natList=x=>"["+x.join(",")+"]", rows=x=>"["+x.map(natList).join(",")+"]";
 const files={},indices={};
 let data="import Init\n\nnamespace "+ns+"\n";
 for(let t=0;t<20;t++)data+="def prefixes"+t+" : List (List Nat) := "+rows(states[t])+"\n\n";
 data+="end "+ns+"\n";files["lean/P196/"+ns+"/Data.lean"]=data;
 const header="namespace "+ns+"\nopen N152CarrySeparation.TerminalPrefixProduct.LiteralBridge\nopen N152CarrySeparation.TerminalPrefixProduct.LiteralBridge.ShortRenewalGate\nopen N76LiteralBridge MovingWall N76CycleLift\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 100000\n\n";
 for(let start=0;start<20;start+=4){
   const label="Phase"+String(start).padStart(2,"0");
   let text=start===0?"import "+root+".Data\nimport P196.N228IndexedPrefixCertificate.Basic\nimport P196.N76LiteralBridge.PeriodicAdapter\n":"import "+root+".Phase"+String(start-4).padStart(2,"0")+"\n";
   if(start===16)text+="import P196.N228RootPrefix174132.Basic\n";
   text+="\n"+header;
   for(let t=start;t<start+4;t++){
     const target=t===19?oldFamilies[20]:states[t+1];
     const targetName=t===19?"N228RootPrefix174132.prefixes20":"prefixes"+(t+1);
     indices[t]=states[t].map(p=>[0,1].map(b=>{
       const z=step(frames[t],p,b);if(z===null)return 0;
       const i=target.findIndex(q=>q.length<=z.length&&q.every((x,j)=>x===z[j]));
       if(i<0)throw Error("missing candidate at phase"+t);return i;
     }));
     if(t===19)text+="/-- The indexed checker permits a shorter target prefix; every surviving\n    phase20 triple begins [2,12], already in the checked old family. -/\n";
     text+="def indices"+t+" : List (Nat × Nat) := ["+indices[t].map(p=>"("+p.join(",")+")").join(",")+"]\n\n";
     text+="theorem indexed"+t+" : N228IndexedPrefixCertificate.check\n    (tableFrame "+t+") "+targetName+" prefixes"+t+" indices"+t+" = true := by\n  decide +kernel\n\n";
     text+="theorem step"+t+" (Q Z : List Nat) (hE : Accept (tableFrame "+t+") Q Z)\n    (hp : HasPrefix prefixes"+t+" Q) : HasPrefix "+targetName+" Z :=\n  N228IndexedPrefixCertificate.indexed_transfer (tableFrame "+t+")\n    prefixes"+t+" "+targetName+" indices"+t+" Q Z\n    (by decide) (by decide) (by decide) indexed"+t+" hp hE\n\n";
   }
   text+="#print axioms step"+(start+3)+"\nend "+ns+"\n";
   files["lean/P196/"+ns+"/"+label+".lean"]=text;
 }
 let body=oldBasicSource.slice(oldBasicSource.indexOf("theorem no_literal_twenty_three"))
   .replaceAll("N228RootPrefix174132",ns).replaceAll("first228_no_prefix174132","first228_no_prefix1741359").replaceAll("[17,4,13,2]","[17,4,13,5,9]");
 for(let t=20;t<23;t++)body=body.replace(":= step"+t+" (Q "+t+")",":= N228RootPrefix174132.step"+t+" (Q "+t+")");
 files["lean/P196/"+ns+"/Basic.lean"]="import "+root+".Phase16\n\n"+header+body;
 const modules=["Data","Phase00","Phase04","Phase08","Phase12","Phase16","Basic"].map(x=>root+"."+x);
 const endpointModules={};
 for(let t=3;t<20;t+=4)endpointModules[ns+".step"+t]=root+".Phase"+String(t-3).padStart(2,"0");
 for(const n of ["no_literal_twenty_three","no_original_twenty_three","first228_no_prefix1741359"])endpointModules[ns+"."+n]=root+".Basic";
 const entry={id:ns,title:"Original First228 prefix1741359 exclusion",scope:"Prepared actual arbitrary-tail five-cell exclusion; compilation and official replay pending. The four-cell parent174135 is not excluded. P196 unresolved.",roots:modules,modules,endpoints:Object.keys(endpointModules),endpoint_modules:endpointModules};
 files["lean/registry.d/"+ns+".json"]=JSON.stringify({[ns]:entry},null,2)+"\n";
 return {files,indices,entry,modules};
}