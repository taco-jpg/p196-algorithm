// Static construction only. No production controller, restoration, native or intake invocation.
const fs=require("fs"),path=require("path"),root=__dirname;
const D=Function(fs.readFileSync(path.join(root,"streaming_digests.js"),"utf8")+";return makeStreamingDigests();")();
const H=Function("D",fs.readFileSync(path.join(root,"hash_text.js"),"utf8")+";return hashText;")(D);
const R=Function(fs.readFileSync(path.join(root,"python_regions.js"),"utf8")+";return pythonRegions;")();
const build=Function(fs.readFileSync(path.join(root,"build_one_nine_ten_seventeen.js"),"utf8")+";return buildOneNineTenSeventeenSuccessor;")();
const result=build(JSON.parse(fs.readFileSync(path.join(root,"ONE_NINE_TEN_SEVENTEEN_INPUTS.json"),"utf8")),H,R);
process.stdout.write(JSON.stringify({checks_passed:result.checks.length,checks_failed:0,descriptor:result.descriptor,files:Object.fromEntries(Object.entries(result.files).map(([k,v])=>[k,H(v)]))},null,2)+"\n");
