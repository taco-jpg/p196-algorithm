async function reproduce(fetchRaw) {
 const checker = await fetchRaw("5d5e72824c4978a456e807de7f79449f5b27d70a");
 const {U,checkPackage} = new Function(checker+"\nreturn {U,checkPackage};")();
 const expect=(raw,p)=>{const q=U.pin(raw);if(q.git_blob!==p.git_blob||q.bytes!==p.bytes||q.sha256!==p.sha256)throw Error("Identity mismatch "+p.git_blob);return raw;};
 expect(checker,{git_blob:"5d5e72824c4978a456e807de7f79449f5b27d70a",bytes:23645,sha256:"a6a6da09fd695da5f5a51181d6066e8abe80699e5d8e870a36c89c8cc164e4f9"});
 const manifestRaw = await fetchRaw("c7870ff2e6e6af75fc16e4ac4870d2a626374bb5");
 expect(manifestRaw,{git_blob:"c7870ff2e6e6af75fc16e4ac4870d2a626374bb5",bytes:1704,sha256:"dcb3ab57633f8e6b67982c56d044dce4ba337efbff77ae32dd11264407b5e754"});
 const manifest=JSON.parse(manifestRaw),parts=[];
 for(const p of manifest.parts)parts.push(expect(await fetchRaw(p.git_blob),p));
 const inputRaw=expect(parts.join(""),manifest.whole);
 const report=JSON.stringify(checkPackage(JSON.parse(inputRaw)),null,2)+"\n";
 return report;
}
// Packaging-only reproduction. No Lean, compiler, kernel replay, old mathematical checker,
// author builder, native controller, registry mutation or activation is invoked.
