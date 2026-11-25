#include "pilot.h"
#include <string.h>
#include <stdlib.h>
int main(int argc, char **argv) {
    if (argc == 2 && (!strcmp(argv[1],"-h") || !strcmp(argv[1],"--help"))) {
        puts("Usage: four-color-pilot search|check CONFIG CERTIFICATE [OUTPUT-PREFIX [--selectors]]\n"
             "       four-color-pilot hubcap INPUT OUTPUT-PREFIX\n"
             "       four-color-pilot step CONFIG CERTIFICATE INDEX OUTPUT\n"
             "Untrusted finite Kempe-game pilot; optionally emit conditional CNF and LRAT.");
        return 0;
    }
    if (argc == 4 && !strcmp(argv[1],"hubcap")) { hubcap_run(argv[2],argv[3]); return 0; }
    if (argc == 6 && !strcmp(argv[1],"step")) {
        char *end; long index = strtol(argv[4],&end,10);
        if (*end || index < 0 || index > 1000000) fail("invalid step index");
        Map map; map_read(&map,argv[2]); kempe_step(&map,argv[3],index,argv[5]); return 0;
    }
    if ((argc < 4 || argc > 6) || (argc == 6 && strcmp(argv[5],"--selectors")) ||
        (strcmp(argv[1],"search") && strcmp(argv[1],"check")))
        fail("usage: four-color-pilot search|check CONFIG CERTIFICATE [OUTPUT-PREFIX]");
    Map map; map_read(&map,argv[2]);
    kempe_run(&map,argv[3],argc >= 5 ? argv[4] : NULL,!strcmp(argv[1],"check"),argc == 6);
    return 0;
}
