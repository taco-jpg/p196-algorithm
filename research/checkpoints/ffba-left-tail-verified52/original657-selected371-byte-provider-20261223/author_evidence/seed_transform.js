(function copy371Seed(old){
const replacements={
"original656":"original657","Original656":"Original657","ORIGINAL656":"ORIGINAL657","native656":"native657","copy656":"copy657",
"original655":"original656","Original655":"Original656","ORIGINAL655":"ORIGINAL656","copy368":"copy370",
"selected370":"selected371","SELECTED370":"SELECTED371","accepted370":"accepted371","closure370":"closure371",
"selected368":"selected370","SELECTED368":"SELECTED370","staged368":"staged370","all368":"all370",
"current707":"current710","accepted707":"accepted710","core707":"core710","core705":"core707","Root176":"Root181",
"52195112493":"52207590636","161403654054":"161443598668",
"3c09676e102f22ff36ebe6e4494a036949665c58":"261f65f1e4d4d55e909a4123e34e9dc6a72368e9",
"68de8fb62c74579d21880de3c8ec83126dc1a29e":"dc12c3299bdb63ee9ebe6a457977eb3eca5b89fd",
"e2f5ee02aecfe1a26082cfd98e6d24bbedb14640":"d736b1c59048ce5bb8ba760a063f5ecae59fb642",
"0c8232d613bbeae8d0a6c82503677fab67664a2e56e8f6506043999a6e2196b2":"795034e516f72896f4b1a119fb8d2cd02b16af7647dfe947e08225736834c814",
"41ab922c4f60f94d8089489eac4b642c3148831a25a5573cf389ffc61e3fa4ed":"45ec1b8dcf3fe431f684c3bd289b877c9797589f3729e9b69f7e0c15b049ffb1",
"6df710a10ec92560186f96bcbc8f91e7d761703290303426aa265fc14b707b2b":"COPY371_SPEC_SHA_PENDING"
};
const re=new RegExp(Object.keys(replacements).sort((a,b)=>b.length-a.length).map(x=>x.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")).join("|"),"g");
let s=old.replace(re,k=>replacements[k]);
const nums={"18009727194":"18013788981","1367945465":"1376035465","306291128":"307040533","866707706":"867457111","304976251":"306291128","705":"707","707":"710","706":"708","368":"370","370":"371","740":"742","741":"743","736":"740","25":"24","26":"25","163":"155","86":"180"};
s=s.replace(/"""[\s\S]*?"""|'''[\s\S]*?'''|"(?:\\.|[^"\\])*"|'(?:\\.|[^'\\])*'|#[^\n]*|\b\d+\b/g,t=>/^\d+$/.test(t)&&nums[t]?nums[t]:t);
const literals=[
["740 pinned accepted","742 pinned accepted"],
['PRIOR_ROOT = "p196_native657_middle_fifteen/lean"','PRIOR_ROOT = "p196_native657_original656_copy370/lean"'],
["len(actual_staged) == 736,\\n","len(actual_staged) == 740,\\n"],
["All705","All707"],["Published707","Published710"],["Original25","Original24"],["executed368","executed370"],["prior368","prior370"],
["ORIGINAL657_SELECTED370_STAGED_INPUT","ORIGINAL657_SELECTED370_PROVIDER_COPY_INPUT"]
];
for(const[a,b]of literals)s=s.split(a).join(b);
return s;
})
