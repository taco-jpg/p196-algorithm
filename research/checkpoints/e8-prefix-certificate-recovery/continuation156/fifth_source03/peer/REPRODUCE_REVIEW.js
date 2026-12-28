function reproduceFifth03GenuineReview(inv,bodies){
 const H=eval(bodies[inv.helpers.H.git_blob]),G=eval(bodies[inv.helpers.G.git_blob]),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 for(const r of inv.inputs){const text=bodies[r.pin.git_blob];if(typeof text!=="string"||!eq(G.textPin(text),r.pin))throw Error("input "+r.pin.git_blob);}
 const read=p=>{const t=bodies[p.git_blob];if(typeof t!=="string"||!eq(G.textPin(t),p))throw Error("ref "+p.git_blob);return t;};
 const parse=p=>JSON.parse(read(p)),I=parse(inv.author_inputs),h=parse(inv.author_handoff),P=parse(inv.packet),M=parse(inv.author_manifest);
 const T=Object.fromEntries(Object.entries(I.refs).map(([k,p])=>[k,read(p)])),functions=Object.fromEntries(Object.entries(inv.verifiers).map(([k,p])=>[k,eval("("+read(p)+")")]));
 const D=functions.derivation(T,bodies,I,H,G,P,h),V=D.constants;
 const results={derivation:D,guard:functions.guard(T,I,V,H,G,P,h),scope:functions.scope(T,bodies,I,V,H,G,M),canonical:functions.canonical(parse(inv.canonical_evidence),I,h,P,bodies,H,G),final_binding:functions.final_binding(parse(inv.final_binding_inputs),I,H,G)};
 const sections={};for(const[k,r]of Object.entries(results)){const e=parse(inv.expected_checks[k]);if(!eq(r.checks,e.checks))throw Error("reproduction "+k);sections[k]=r.checks.length;}
 const author=eval("("+read(inv.author_verifier)+")")(I,bodies,H,G),authorText=JSON.stringify(author,null,2)+"\n";
 if(!eq(G.textPin(authorText),inv.author_static_checks))throw Error("author static byte reproduction");
 return{schema:"p196.fifth-source03-prepare-genuine-full-reproduction.v1",status:"PASS",subject:inv.subject,ordinary_input_count:inv.inputs.length,ordinary_input_bytes:inv.ordinary_unique_input_bytes,independent_check_count:Object.values(sections).reduce((a,b)=>a+b,0),sections,author_static_check_count:author.checks.length,author_static_exact_pin:G.textPin(authorText),author_checks_counted_as_independent:false,network_calls:0,compiler_invocations:0,accepted_proof_replays:0,original_requests:0,opaque_body_reads:0,ref_actions:0,compiled:false};
}
