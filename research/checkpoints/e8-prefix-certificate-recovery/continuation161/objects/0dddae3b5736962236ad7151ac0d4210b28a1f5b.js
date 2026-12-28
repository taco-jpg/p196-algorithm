function ReproduceSeventhCollector(blobs){
 const pins={"verifier":{"git_blob":"eba6b08e2eb8d64242aaea6c0687ff60211e0101","sha256":"ca11a03dead6bdcf659f1960097bfb385945d64889641c4eac5f95e334f2bcf9","bytes":13751},"inputs":{"git_blob":"728068f645cc088b2aee3738abecda2af22e67cd","sha256":"6d0402bdfbcaa6a6713a702afba048906acab60806aa08abbc588eb851c91333","bytes":5787},"expected_checks":{"git_blob":"a6cbd7e90b1a9bd8cf303c19158f440f4b7355ce","sha256":"3e38944a81dca8881bab709e384bb7f71f7f03d8b6da830372d82eb6b76a47c0","bytes":100741},"H":{"git_blob":"bf64ce3b3d936f120ef6fde3438353dfa885faa4","sha256":"07aa0a03265d8afb0062b4c2d17e8a58991621965c8e71b6fd6f0113ef0c8111","bytes":2342},"G":{"git_blob":"22b22ee560f7e90636b8544186ff42af8ea762bd","sha256":"c243d33ba6abdb2659beeae65aed4c61a2ecaff6db3b732faa65670acff8b55d","bytes":1659}};
 const load=key=>{if(key!=="RootRecoveryUtilitiesSource")throw Error("unsupported helper");return blobs[pins.H.git_blob];};
 const H=eval(blobs[pins.H.git_blob]),G=eval(blobs[pins.G.git_blob]);
 const same=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
 for(const k of ["H","G","verifier","inputs"])if(!same(G.textPin(blobs[pins[k].git_blob]),pins[k]))throw Error("exact body "+k);
 const I=JSON.parse(blobs[pins.inputs.git_blob]),B={};for(const p of Object.values(I.files)){const s=blobs[p.git_blob];if(typeof s!=="string"||!same(G.textPin(s),p))throw Error("input "+p.git_blob);B[p.git_blob]=s;}
 const memo=new Map(),MG={...G,textPin:s=>{if(!memo.has(s))memo.set(s,G.textPin(s));return memo.get(s);}};
 const result=eval("("+blobs[pins.verifier.git_blob]+")")(I,B,H,MG),text=JSON.stringify(result,null,2)+"\n";
 if(!same(G.textPin(text),pins.expected_checks))throw Error("complete output differs");
 return {schema:"p196.e8.seventh-carry625-source01-first-collector-reproduction.v1",status:"EXACT_COMPLETE_OUTPUT_REPRODUCED",verifier:pins.verifier,inputs:pins.inputs,checks:pins.expected_checks,count:result.check_count,helpers:{H:pins.H,G:pins.G},compiler_calls:0,production_execution:0,original_requests:0,ref_writes:0};
}
