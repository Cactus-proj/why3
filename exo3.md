
# observer comment gcc compile une boucle

## prenons par exemple le programme suivant qui calcule 1+2+...+n :

    long f (long n) {
        long s = 0;
        while (n > 0) s += n--;
        return s;
    }

avec `gcc -Og` on obtient

     f:     movl    $0, %eax
            jmp     .L2
    .L3:    addq    %rdi, %rax
            leaq    -1(%rdi), %rdi
    .L2:    testq   %rdi, %rdi
            jg      .L3
            ret

avec `gcc -O1` ou `gcc -O2` on obtient

    f:      xorl    %eax, %eax
            testq   %rdi, %rdi
            jle     .L4
    .L3:    addq    %rdi, %rax
            subq    $1, %rdi
            jne     .L3
            ret
    .L4:    ret

on note en particulier

- que le test est fait une première fois à l'extérieur
- puis à chaque itération en tirant partie des drapeaux fixés par `sub`

## avec une boucle do while maintenant

    long f (long n) {
        long s = 0;
        do s += n; while (--n);
        return s;
    }

avec `gcc -Og` ou `gcc -O1` on obtient quelque chose d'immédiat,
``identique'' au code C :

    f:      movl    $0, %eax
    .L2:    addq    %rdi, %rax
            subq    $1, %rdi
            jne     .L2
            ret

avec `gcc -O2`, en revanche, le code devient plus complexe
(explications dans la marge) :

    f:      xorl    %eax, %eax
            leaq    -1(%rdi), %rdx
            testb   $1, %dil          # teste la parité de n
            je      .L2
            movq    %rdi, %rax        # traite le cas impair
            movq    %rdx, %rdi
            testq   %rdx, %rdx        # et teste si n=1
            je      .L11
    .L2:
            leaq    -1(%rax,%rdi,2), %rax   # procède de 2 en 2 en faisant
            subq    $2, %rdi                # s += n + n-1; n -= 2
            jne     .L2
            ret
    .L11:
            ret
