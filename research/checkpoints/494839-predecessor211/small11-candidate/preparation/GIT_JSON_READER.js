async function fetchGitJSON(key, url, tools, load, store) {
    const previous = load(key);
    if (previous?.status === "OBSERVED_COMPLETE") return previous.value;
    const response = await tools.mcp__codex_apps__github_fetch({url});
    store(key + "/response", response);
    if (response.isError || typeof response.structuredContent?.content !== "string")
        throw Error("Git metadata fetch failed: " + key);
    const value = JSON.parse(response.structuredContent.content);
    store(key, {value, raw:response.structuredContent.content, url, status:"OBSERVED_COMPLETE"});
    return value;
}
