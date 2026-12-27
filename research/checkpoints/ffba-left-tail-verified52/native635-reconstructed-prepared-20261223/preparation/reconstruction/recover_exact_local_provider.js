
const H=Function(load("native635_helpers_code")+load("native635_reconstruction_helpers")+";return {identity,need,literalMap,integerMap,lineInverse};")();
const old=load("native635_baseline_provider"),spec=JSON.parse(load("native635_baseline_spec")),scope=load("native635_reconstruction_scope"),newCore=H.identity(load("native635_baseline_core648")).sha256;
const prefixEdits={
 'acceptance["accepted_ordinals"] == [645]':'acceptance["accepted_ordinals"] == [646, 647, 648]',
 'len(originals) == 1':'len(originals) == 3',
 '[row["position"] for row in originals] == [1]':'[row["position"] for row in originals] == [1, 2, 3]',
 'plan["targets"][:1]':'plan["targets"][:3]',
 'acceptance["failed_target"]["position"] == 2':'acceptance["failed_target"]["position"] == 4',
 '"ORIGINAL633_ACCEPTED_PREFIX_TARGET": 1':'"ORIGINAL633_ACCEPTED_PREFIX_TARGET": 3'
};
let source=old;for(const[a,b]of Object.entries(prefixEdits)){H.need(source.includes(a),"Context "+a);source=source.split(a).join(b);}
const strings={
 'p196_native633_phase40_sources_remaining':'p196_native634_phase42_preimages_remaining',
 'p196_native633_original632_copy309':'p196_native634_original633_copy310',
 'P196_Original633_52027504426.zip':'P196_Original634_52030549422.zip',
 'prior_selected309_pairs':'prior_selected310_pairs','prior_copy632_spec':'prior_copy633_spec',
 'ORIGINAL633_SELECTED309_INPUT':'ORIGINAL634_SELECTED310_INPUT',
 'ORIGINAL633_ACCEPTED_PREFIX_TARGET':'ORIGINAL634_ACCEPTED_PREFIX_TARGET',
 'selected310':'selected313','Selected310':'Selected313','SELECTED310':'SELECTED313','Exact310':'Exact313',
 'prior309':'prior310','copy633':'copy634','core645':'core648',
 'original633':'original634','Original633':'Original634','ORIGINAL633':'ORIGINAL634',
 'original632':'original633','Original632':'Original633','ORIGINAL632':'ORIGINAL633',
 'Original9 plan scope':'Original8 plan scope',
 'ACCEPTED_EXACT_ONE_ORIGINAL_PREFIX_BATCH_FAILED':'ACCEPTED_EXACT_THREE_ORIGINAL_PREFIX_BATCH_FAILED',
 'Exact one appended tuple':'Exact three appended tuples',
 [spec.authority.core_sha256]:newCore,
 [H.identity(load("native635_baseline_spec")).sha256]:'c3280c5cfdb6df4e4f6140d1565b6b7c979b34e50169fb1b50ed9f781e0d2e60',
 [spec.artifact.sha256]:scope.original.artifact_sha256,
 [spec.original.head]:scope.original.candidate
};
const numbers={17941749672:17944036992,1019885159:1022114576,52027504426:52030549422,160865820227:160875709008,644:645,645:648,309:310,310:313,620:626,621:627,225087055:226184290,226184290:227523964,786600868:787940542,9:8,44:39};
source=H.integerMap(H.literalMap(source,strings),numbers);
store("native635_reconstructed_provider_prior_metadata",source);
store("native635_provider_transform",{prefixEdits,strings,numbers,line_inverse:H.lineInverse(old,source)});
const p=H.identity(source);
H.need(p.sha256==="7aeeac1e9b7c84ade3c59133e3e30eb2eb39376c9d73e36e3e056a73a1cd15d0"&&p.bytes===25305,"Exact former local provider pin: "+JSON.stringify(p));
text({provider_reconstruction_exact:true,pin:p,changed_lines:H.lineInverse(old,source).edits.length});
