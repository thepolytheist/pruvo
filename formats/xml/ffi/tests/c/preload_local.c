/* Loads formats/xml/ffi/tests/c/preload_local_lib.c's library with RTLD_LOCAL, as Python loads an extension
 * module, and runs its parse. Not linked with libxml2 itself. */
#define _POSIX_C_SOURCE 200809L
#include <dlfcn.h>
#include <stdio.h>

int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    void *h = dlopen(argv[1], RTLD_NOW | RTLD_LOCAL);
    if (h == NULL) {
        printf("dlopen: %s\n", dlerror());
        return 1;
    }
    int (*parse)(void) = (int (*)(void))dlsym(h, "local_parse");
    if (parse == NULL) {
        printf("dlsym: %s\n", dlerror());
        return 1;
    }
    int r = parse();
    if (r != 0) {
        printf("local_parse failed: %d\n", r);
        return 1;
    }
    printf("ok\n");
    return 0;
}
