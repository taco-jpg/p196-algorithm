function verifyExactMetadata(inverses,bodies,G){
 const checks=[],equal=(a,b)=>JSON.stringify(a)===JSON.stringify(b),encode=o=>JSON.stringify(o,null,2)+"\n";
 function c(id,pass){checks.push({id,pass:!!pass});if(!pass)throw Error(id);}
 function body(pin){const s=bodies[pin.git_blob];c("full body "+pin.git_blob,typeof s==="string"&&equal(G.textPin(s),pin));return s;}
 function patch(obj,groups,reverse,label){const out=JSON.parse(JSON.stringify(obj));for(const g of groups){const path=g.path,from=reverse?"after":"before",to=reverse?"before":"after";let p=out;for(const k of path.slice(0,-1)){c(label+" parent "+path.join("/"),p&&typeof p==="object"&&Object.prototype.hasOwnProperty.call(p,k));p=p[k];}const k=path.at(-1),present=Object.prototype.hasOwnProperty.call(p,k);c(label+" exact old presence "+path.join("/"),present===g[from+"_present"]);c(label+" exact old value "+path.join("/"),!present||equal(p[k],g[from]));if(g[to+"_present"])p[k]=JSON.parse(JSON.stringify(g[to]));else delete p[k];}return out;}
 const units=[...inverses.metadata.units,{role:"packet",...inverses.packet}];
 for(const u of units){const before=body(u.before),after=body(u.after);c(u.role+" exact forward bytes",encode(patch(JSON.parse(before),u.groups,false,u.role+"/forward"))===after);c(u.role+" exact reverse bytes",encode(patch(JSON.parse(after),[...u.groups].reverse(),true,u.role+"/reverse"))===before);}
 const v=inverses.metadata.verifier,b=body(v.before),a=body(v.after),r=v.region;
 c("verifier exact old slice",b.slice(r.start_utf16,r.start_utf16+r.before.length)===r.before);
 c("verifier complete forward",b.slice(0,r.start_utf16)+r.after+b.slice(r.start_utf16+r.before.length)===a);
 c("verifier exact new slice",a.slice(r.start_utf16,r.start_utf16+r.after.length)===r.after);
 c("verifier complete reverse",a.slice(0,r.start_utf16)+r.before+a.slice(r.start_utf16+r.after.length)===b);
 c("metadata no Lean source changes",inverses.metadata.source_changes===0);
 c("metadata no API changes",inverses.metadata.API_changes===0);
 c("packet no Lean source changes",inverses.packet.source_changes===0);
 c("packet no API changes",inverses.packet.API_changes===0);
 return{schema:"p196.supplied-two18.independent-metadata-inverse-checks.v1",status:"PASS",pass_count:checks.length,fail_count:0,groups:units.map(u=>({role:u.role,count:u.groups.length})),verifier_regions:1,checks};
}