def audit_batches(project):
    """The exact imports used by each endpoint audit, also needed by the build."""
    batches = collections.defaultdict(list)
    if project.get("endpoint_modules"):
        for endpoint in project["endpoints"]:
            batches[(project["endpoint_modules"][endpoint],)].append(endpoint)
    elif project["endpoints"]:
        batches[tuple(project["roots"])] = project["endpoints"]
    return batches

