function deriveFinite196Native5Controller(){
 const IO=new Function("tools","store","load",load("io_raw")+";return{H,raw,get,put};")(tools,store,load),H=IO.H(),old=load("finite196_native4_controller_raw");
 let source=old;const regions=[];
 const replace=(before,after,name)=>{const offset_utf16=source.indexOf(before);if(offset_utf16<0||source.indexOf(before,offset_utf16+1)>=0)throw Error("Unique replacement "+name);regions.push({name,offset_utf16,before,after});source=source.slice(0,offset_utf16)+after+source.slice(offset_utf16+before.length);};
 const replaceAll=(before,after,name)=>{const n=source.split(before).length-1;if(!n)throw Error(name);regions.push({name,global:true,before,after,occurrences:n});source=source.replaceAll(before,after);};
 replaceAll("finite196-native4","finite196-native5","fresh execution namespace");
 replaceAll("FINITE196_NATIVE4","FINITE196_NATIVE5","fresh receipt schema namespace");
 replace("MANIFEST_PIN="+JSON.stringify(load("finite196_native4_manifest_pin")),"MANIFEST_PIN="+JSON.stringify(load("finite196_native5_manifest_pin")),"fresh immutable manifest");
 replace("EXPECTED_COUNTS="+JSON.stringify(load("native4_expected_counts")),"EXPECTED_COUNTS="+JSON.stringify(load("native5_expected_counts")),"fresh source byte count");
 replace("CURRENT_CONSUMED_COUNT=1004","CURRENT_CONSUMED_COUNT=1006","actual two rejected identities consumed");
 const before=`    previous = json.loads(get_blob(m["baseline"]["current1004"]))
    require(previous["schema"] == "P196_CURRENT_ORIGINAL1004_CONSUMPTION_V1" and
        previous["status"] == "ROOT_ADOPTED_CURRENT_EXACT1004" and
        previous["native3_adoption"] == m["baseline"]["adoption"] and
        previous["count"] == CURRENT_CONSUMED_COUNT and
        len(set(previous["excluded_source_ids"])) == CURRENT_CONSUMED_COUNT,
        "Exact current1004 consumed identities")
    require(previous["excluded_source_ids"] ==
        m["current_consumption"]["excluded_source_ids"] and
        m["current_consumption"]["authority"] == m["baseline"]["current1004"] and
        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,
        "Complete current1004 exclusion set")`;
 const after=`    prior_consumption = json.loads(get_blob(m["baseline"]["current1004"]))
    require(prior_consumption["schema"] == "P196_CURRENT_ORIGINAL1004_CONSUMPTION_V1" and
        prior_consumption["status"] == "ROOT_ADOPTED_CURRENT_EXACT1004" and
        prior_consumption["native3_adoption"] == m["baseline"]["adoption"] and
        prior_consumption["count"] == 1004 and
        len(set(prior_consumption["excluded_source_ids"])) == 1004,
        "Literal prior current1004 consumed identities")
    failure_adoption = json.loads(get_blob(m["baseline"]["native4_adoption"]))
    require(failure_adoption["schema"] == "P196_FINITE196_NATIVE4_ROOT_ADOPTION_V1" and
        failure_adoption["status"] == "ROOT_ADOPTED_COMPLETE_FAILURE_PARTITION_ZERO_ADMISSIONS" and
        failure_adoption["origin"]["run_id"] == 53132028288 and
        failure_adoption["prior_adoption"] == m["baseline"]["adoption"] and
        failure_adoption["qualified_providers"] == m["baseline"]["qualified106"] and
        failure_adoption["findings"] == [] and
        failure_adoption["source_and_type_admissions"] == [] and
        failure_adoption["provider_count_after_admission"] == 106 and
        failure_adoption["consumed"] == failure_adoption["rejected_sources"] and
        len(failure_adoption["consumed"]) == 2 and
        len(failure_adoption["uninvoked"]) == 2,
        "Exact actual Native4 failure partition retained")
    previous = json.loads(get_blob(m["baseline"]["current1006"]))
    expected_consumed = sorted(set(prior_consumption["excluded_source_ids"]) |
        {x["source"]["git_blob"] for x in failure_adoption["consumed"]})
    require(previous["schema"] == "P196_CURRENT_ORIGINAL1006_CONSUMPTION_V1" and
        previous["status"] == "ROOT_ADOPTED_CURRENT_EXACT1006" and
        previous["prior_context"] == m["baseline"]["current1004"] and
        previous["native4_adoption"] == m["baseline"]["native4_adoption"] and
        previous["entered_native4"] == failure_adoption["consumed"] and
        previous["native4_uninvoked"] == failure_adoption["uninvoked"] and
        previous["count"] == CURRENT_CONSUMED_COUNT and
        previous["excluded_source_ids"] == expected_consumed and
        len(expected_consumed) == CURRENT_CONSUMED_COUNT,
        "Exact current1006 consumed identities")
    require(previous["excluded_source_ids"] ==
        m["current_consumption"]["excluded_source_ids"] and
        m["current_consumption"]["authority"] == m["baseline"]["current1006"] and
        m["current_consumption"]["count"] == CURRENT_CONSUMED_COUNT,
        "Complete current1006 exclusion set")`;
 replace(before,after,"preserve prior qualification and bind rejected-source consumption");
 return{source,inverse:{schema:"P196_FINITE196_NATIVE5_COMPLETE_CONTROLLER_INVERSE_V1",before:load("finite196_native4_controller_pin"),after:H.textPin(source),before_full_utf8:old,after_full_utf8:source,regions,qualification:"Only current identity/count bindings and exact Native4 failure consumption are changed. Original source/type/runtime/axiom gates remain literal."}};
}